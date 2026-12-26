"""Vector figures for the manuscript. Uses reportlab and the generated CSV files."""
from pathlib import Path
from math import log10
import csv
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
root=Path(__file__).resolve().parent
fig=root.parent/'figures'
fig.mkdir(exist_ok=True)
def data(name):
    with (root/name).open() as f: return [[float(z) for z in row] for row in list(csv.reader(f))[1:]]
ink='#192f41'; teal='#00746d'; blue='#1b55a0'; rust='#ae451f'; grid='#d4dfe5'
def page(name,h):
    global c
    c=canvas.Canvas(str(fig/(name+'.pdf')),pagesize=(540,h),invariant=1)
    c.setTitle(name.title())
def txt(x,y,s,size=10,col=ink,font='Helvetica',align='left'):
    c.setFont(font,size);c.setFillColor(HexColor(col))
    {'left':c.drawString,'mid':c.drawCentredString,'right':c.drawRightString}[align](x,y,str(s))
def line(x,y,u,v,col=grid,lw=.56,dash=()):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw);c.setDash(dash)
    c.line(x,y,u,v);c.setDash([])
def dot(x,y,col,r=2.4):
    c.setFillColor(HexColor(col));c.circle(x,y,r,stroke=0,fill=1)
class Axis:
    def __init__(self,x0,w,xlim,ylim,xt,yt,title,xl,top=155,log=False):
        y0=34
        tr=log10 if log else lambda z:z
        self.x=lambda x:x0+w*(tr(x)-tr(xlim[0]))/(tr(xlim[1])-tr(xlim[0]))
        self.y=lambda y:y0+(top-y0)*(y-ylim[0])/(ylim[1]-ylim[0])
        txt(x0-3,top+13,title,10.7,ink,'Helvetica-Bold')
        for val,label in yt:
            y=self.y(val)
            line(x0,y,x0+w,y,grid if val else '#7f929d',.5 if val else .86)
            txt(x0-5,y-3,label,9,align='right')
        for val,label in xt:
            x=self.x(val);line(x,y0,x,y0-3,ink);txt(x,y0-14,label,9,align='mid')
        line(x0,y0,x0,top,ink);line(x0,y0,x0+w,y0,ink)
        txt(x0+w/2,4,xl,9.8,align='mid')
    def curve(self,xy,col,lw=1.8,dash=(),dots=False):
        x,y=self.x,self.y
        pts=[(x(a),y(b)) for a,b in xy]
        p=c.beginPath();p.moveTo(*pts[0])
        for t in pts[1:]:p.lineTo(*t)
        c.setStrokeColor(HexColor(col));c.setLineWidth(lw);c.setDash(dash);c.drawPath(p);c.setDash([])
        if dots:
            for a,b in pts: dot(a,b,col)
def tk(*vv):return [(v,str(v)) for v in vv]
page('scales',203)
a=Axis(31,213,(0,16),(0,6.1),tk(0,1,4,9,16),tk(0,1,2,3,4,5,6),'A   Moment exponent','Moment order p',148)
a.curve([(0,0),(1,1),(4,2),(9,3),(16,4)],teal,2.2,dots=True)
a.curve([(4,2),(16,5)],blue,1.65,[5,2])
a.curve([(1,1),(16,6)],rust,1.5,[2,2])
for x,name,col,dash in [(9,'Smooth',teal,()),(92,'Matern 3/2',blue,(5,2)),(189,'Log case',rust,(2,2))]:
    line(x,189,x+16,189,col,1.8,dash);txt(x+20,186,name,9,col)
b=Axis(308,211,(1.5,8.12),(-.39,-.26),tk(2,3,4,5,6,7,8),tk(-.38,-.34,-.30,-.26),'B   Fourth-moment offset','Base-10 logarithm of log s',148)
line(308,b.y(-.374),519,b.y(-.374),ink,1,[4,2])
b.curve([(log10(row[0]),row[3]) for row in data('offset.csv')],rust,1.55,dots=True)
txt(418,b.y(-.374)+10,'Limit near -0.374',9.4,ink)
txt(306,186,'124 spatial nodes',9,rust);txt(420,186,'512-mode check',9,ink)
c.showPage();c.save()
page('crossings',189)
d=data('curves.csv')
a=Axis(32,130,(1,1e6),(-.15,.185),[(1,1),(100,100),(1e4,'10k'),(1e6,'1M')],tk(-.1,0,.1),'A   First count','Intensity s',150,True)
a.curve([(v[2],v[3]) for v in d],teal)
b=Axis(207,137,(1.,6.),(-12,48),tk(1,2,3,4,5,6),tk(-10,0,20,40),'B   Small thresholds','Threshold x (thousandths)',150)
b.curve([(1e3*v[0],1e6*v[1]*v[0]) for v in d if v[0]<=.006],blue)
e=Axis(386,141,(.5,2.),(-1.3,2.45),tk(.5,1.,1.5,2.),tk(-1,0,1,2),'C   Larger thresholds','Threshold x',150)
e.curve([(v[0],1e3*v[1]*v[0]) for v in d if .5<=v[0]<=2.],blue)
for ax,x0,label,dx,dy in [(a,607.286,'607.3',5,10),(b,3.42113,'3.421',-31,14),(e,.88524,'0.885',3,13)]:
    xx,yy=ax.x(x0),ax.y(0)
    dot(xx,yy,rust,2.8)
    txt(xx+dx,yy+dy,label,9.6,rust,'Helvetica-Bold')
c.showPage();c.save()
