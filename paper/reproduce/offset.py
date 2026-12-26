"""Finite-strength check of the second term, independent of the spectral calculation."""
from integer_check import check
import csv
from pathlib import Path
import numpy as np
if __name__=='__main__':
    vals=[]
    for order in (52,84,124):
        q=check(order,12,100,12)
        vals.append(q[:,2]/12-np.log(q[:,0]))
    print('log s and finite offsets',np.array([q[:,0],*vals]).T)
    assert abs(vals[-1][-1]+.374)<.0001
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('log_s C52 C84 C124'.split())
        w.writerows(zip(q[:,0],*vals))
