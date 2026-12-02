(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope Z_scope.

 
Definition K_READ : Z := 0.
Definition K_WRITE : Z := 1.
Definition K_LSEEK : Z := 2.
Definition K_OPEN : Z := 3.
Definition K_CLOSE : Z := 4.
Definition K_FCNTL : Z := 5.
Definition NKINDS : Z := 6.
Definition PLAN_MAX : Z := 256.
Definition FILE_MAX : Z := 1048576.
Definition NFD : Z := 64.
Definition FD_BASE : Z := 3.
Definition SHORT_N : Z := 24.

 
Definition O_ACCMODE : Z := 3.
Definition O_RDONLY : Z := 0.
Definition O_WRONLY : Z := 1.
Definition O_RDWR : Z := 2.
Definition O_CREAT : Z := 64.
Definition O_EXCL : Z := 128.
Definition O_NOCTTY : Z := 256.
Definition O_TRUNC : Z := 512.
Definition O_APPEND : Z := 1024.
Definition O_NONBLOCK : Z := 2048.
Definition O_DIRECT : Z := 16384.
Definition O_LARGEFILE : Z := 32768.
Definition O_NOATIME : Z := 262144.
Definition O_CLOEXEC : Z := 524288.
Definition F_GETFD : Z := 1.
Definition F_SETFD : Z := 2.
Definition F_GETFL : Z := 3.
Definition F_SETFL : Z := 4.
Definition FD_CLOEXEC : Z := 1.
Definition SEEK_SET : Z := 0.
Definition SEEK_CUR : Z := 1.
Definition SEEK_END : Z := 2.
 
Definition OPEN_OK_BITS : Z :=
  Z.lor O_ACCMODE (Z.lor O_CREAT (Z.lor O_EXCL (Z.lor O_TRUNC (Z.lor O_APPEND (Z.lor O_NONBLOCK
    (Z.lor O_CLOEXEC (Z.lor O_NOCTTY O_LARGEFILE))))))).
Definition OPEN_STATUS_BITS : Z := Z.lor O_APPEND O_NONBLOCK.
Definition SETFL_BITS : Z := Z.lor O_APPEND (Z.lor O_NONBLOCK (Z.lor O_DIRECT O_NOATIME)).
Definition MAX_RW_COUNT : Z := 2147479552.           
Definition INT64_MAX : Z := 2 ^ 63 - 1.
Definition SSIZE_MAX : Z := 2 ^ 63 - 1.

 
Definition ENOENT : Z := 2.
Definition EINTR : Z := 4.
Definition EIO : Z := 5.
Definition EBADF : Z := 9.
Definition EAGAIN : Z := 11.
Definition ENOMEM : Z := 12.
Definition EACCES : Z := 13.
Definition EFAULT : Z := 14.
Definition EEXIST : Z := 17.
Definition EINVAL : Z := 22.
Definition ENFILE : Z := 23.
Definition EMFILE : Z := 24.
Definition EFBIG : Z := 27.
Definition ENOSPC : Z := 28.
Definition ESPIPE : Z := 29.

Definition nclass (k : Z) : Z :=
  if k =? K_READ then 6 else if k =? K_WRITE then 6 else if k =? K_LSEEK then 3 else
  if k =? K_OPEN then 5 else if k =? K_CLOSE then 3 else 1.
Definition short_tab : list Z :=
  [1; 2; 3; 4; 7; 8; 15; 16; 31; 32; 63; 64; 127; 128; 255; 256; 511; 512; 1023; 1024; 4095; 4096; 0; 0].

 
Definition m32 (x : Z) : Z := x mod 2 ^ 32.
Definition m64 (x : Z) : Z := x mod 2 ^ 64.
Definition s64 (x : Z) : Z := let y := m64 x in if y <? 2 ^ 63 then y else y - 2 ^ 64.
Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition zmin (a b : Z) : Z := if a <? b then a else b.

Definition nthz (l : list Z) (i : Z) : Z := nth (Z.to_nat i) l 0.
Definition setz (l : list Z) (i v : Z) : list Z :=
  firstn (Z.to_nat i) l ++ v :: skipn (S (Z.to_nat i)) l.
 
Definition upd_range (l : list Z) (lo : Z) (xs : list Z) : list Z :=
  firstn (Z.to_nat lo) l ++ firstn (length l - Z.to_nat lo) xs ++ skipn (Z.to_nat lo + length xs) l.
Definition slice (l : list Z) (lo n : Z) : list Z := firstn (Z.to_nat n) (skipn (Z.to_nat lo) l).

 
 
Record desc := mkDesc { d_used : Z; d_acc : Z; d_status : Z; d_cloexec : Z; d_off : Z }.
Definition desc_zero : desc := mkDesc 0 0 0 0 0.

Record sysS := mkSys {
  s_absent : bool;           
  s_size : Z;                
  s_bytes : list Z;          
  s_fds : list desc;         
  s_tab : list (list Z);     
  s_len : list Z;            
  s_pos : list Z;            
  s_calls : list Z }.        

Definition with_absent (s : sysS) (b : bool) : sysS :=
  mkSys b (s_size s) (s_bytes s) (s_fds s) (s_tab s) (s_len s) (s_pos s) (s_calls s).
Definition with_size (s : sysS) (n : Z) : sysS :=
  mkSys (s_absent s) n (s_bytes s) (s_fds s) (s_tab s) (s_len s) (s_pos s) (s_calls s).
Definition with_bytes (s : sysS) (b : list Z) : sysS :=
  mkSys (s_absent s) (s_size s) b (s_fds s) (s_tab s) (s_len s) (s_pos s) (s_calls s).
Definition with_fds (s : sysS) (f : list desc) : sysS :=
  mkSys (s_absent s) (s_size s) (s_bytes s) f (s_tab s) (s_len s) (s_pos s) (s_calls s).
Definition with_plan (s : sysS) (t : list (list Z)) (l p : list Z) : sysS :=
  mkSys (s_absent s) (s_size s) (s_bytes s) (s_fds s) t l p (s_calls s).
Definition with_counts (s : sysS) (p c : list Z) : sysS :=
  mkSys (s_absent s) (s_size s) (s_bytes s) (s_fds s) (s_tab s) (s_len s) p c.

Definition fd_slot (s : sysS) (i : Z) : desc := nth (Z.to_nat i) (s_fds s) desc_zero.
Definition set_slot (s : sysS) (i : Z) (d : desc) : sysS :=
  with_fds s (firstn (Z.to_nat i) (s_fds s) ++ d :: skipn (S (Z.to_nat i)) (s_fds s)).
Definition set_off (d : desc) (o : Z) : desc := mkDesc (d_used d) (d_acc d) (d_status d) (d_cloexec d) o.

 
 
Definition tick (s : sysS) (k : Z) : Z * sysS :=
  let i := nthz (s_pos s) k in
  let s' := with_counts s (setz (s_pos s) k (m32 (i + 1))) (setz (s_calls s) k (m32 (nthz (s_calls s) k + 1))) in
  (if i <? nthz (s_len s) k then nthz (nth (Z.to_nat k) (s_tab s) []) i else -1, s').

Definition entry_class (k e : Z) : Z := if e <? 0 then 0 else e mod nclass k.
Definition entry_arg (k e : Z) : Z := if e <? 0 then 0 else e / nclass k.

 
Definition short_count (m arg : Z) : Z :=
  let idx := arg mod SHORT_N in
  let k := if idx =? 22 then m / 2 else if idx =? 23 then m - 1 else nthz short_tab idx in
  let k := if k <? 1 then 1 else k in
  if k >? m - 1 then m - 1 else k.

 
Definition file_truncate (s : sysS) (n : Z) : sysS :=
  let top := zmin (s_size s) FILE_MAX in
  let s := if n <? top then with_bytes s (upd_range (s_bytes s) n (repeat 0 (Z.to_nat (top - n)))) else s in
  with_size s n.

 
Definition file_copy_out (s : sysS) (pos n : Z) : list Z :=
  let a := if pos <? FILE_MAX then zmin (FILE_MAX - pos) n else 0 in
  slice (s_bytes s) pos a ++ repeat 0 (Z.to_nat (n - a)).

 
Definition file_copy_in (s : sysS) (pos : Z) (src : list Z) (n : Z) : sysS :=
  if pos <? FILE_MAX then with_bytes s (upd_range (s_bytes s) pos (firstn (Z.to_nat (zmin (FILE_MAX - pos) n)) src))
  else s.

Definition desc_of (s : sysS) (fd : Z) : option desc :=
  if (fd <? FD_BASE) || (fd >=? FD_BASE + NFD) then None
  else let d := fd_slot s (fd - FD_BASE) in if d_used d =? 0 then None else Some d.

Definition nfds_open (s : sysS) : Z :=
  Z.of_nat (length (filter (fun d => negb (d_used d =? 0)) (firstn (Z.to_nat NFD) (s_fds s)))).

 
Definition open_check (s : sysS) (flags : Z) : Z :=
  if negb (Z.land flags (Z.lnot OPEN_OK_BITS) =? 0) then EINVAL
  else if Z.land flags O_ACCMODE =? O_ACCMODE then EINVAL
  else if nfds_open s >=? NFD then EMFILE
  else if s_absent s && (Z.land flags O_CREAT =? 0) then ENOENT
  else if negb (s_absent s) && negb (Z.land flags O_CREAT =? 0) && negb (Z.land flags O_EXCL =? 0) then EEXIST
  else 0.

 
Fixpoint first_free (fds : list desc) (i : Z) : option Z :=
  match fds with
  | [] => None
  | d :: r => if d_used d =? 0 then Some i else first_free r (i + 1)
  end.

 
Definition open_commit (s : sysS) (flags : Z) : Z * sysS :=
  let s := if s_absent s then file_truncate (with_absent s false) 0
           else if negb (Z.land flags O_TRUNC =? 0) then file_truncate s 0 else s in
  match first_free (firstn (Z.to_nat NFD) (s_fds s)) 0 with
  | Some i =>
      (FD_BASE + i,
       set_slot s i (mkDesc 1 (Z.land flags O_ACCMODE) (Z.land flags OPEN_STATUS_BITS)
                            (b2z (negb (Z.land flags O_CLOEXEC =? 0))) 0))
  | None => (-1, s)
  end.

Definition getfl_of (d : desc) : Z := Z.lor (Z.lor (d_acc d) (d_status d)) O_LARGEFILE.

 
Definition rw_overflows (off n : Z) : bool := s64 (m64 off + m64 n) <? 0.

Definition nonblock (d : desc) : bool := negb (Z.land (d_status d) O_NONBLOCK =? 0).

 
 

 
Definition sys_open (s : sysS) (e flags : Z) : Z * Z * sysS :=
  let (en, s) := tick s K_OPEN in
  let err := open_check s flags in
  if negb (err =? 0) then (-1, err, s)
  else
    let cls := entry_class K_OPEN en in
    if cls =? 1 then (-1, ENOMEM, s)
    else if cls =? 2 then (-1, EACCES, s)
    else if cls =? 3 then (-1, EMFILE, s)
    else if cls =? 4 then (-1, ENFILE, s)
    else let (fd, s) := open_commit s flags in (fd, e, s).

 
Definition sys_read (s : sysS) (e fd n : Z) (buf_null : bool) : Z * Z * list Z * sysS :=
  let (en, s) := tick s K_READ in
  match desc_of s fd with
  | None => (-1, EBADF, [], s)
  | Some d =>
    if d_acc d =? O_WRONLY then (-1, EBADF, [], s)
    else if n >? SSIZE_MAX then (-1, EFAULT, [], s)
    else if rw_overflows (d_off d) n then (-1, EINVAL, [], s)
    else
      let m := if (0 <=? d_off d) && (d_off d <? s_size s) then s_size s - d_off d else 0 in
      let m := if m >? n then n else m in
      let m := if m >? MAX_RW_COUNT then MAX_RW_COUNT else m in
      if buf_null && negb (m =? 0) then (-1, EFAULT, [], s)
      else
        let cls := entry_class K_READ en in
        let fin (k : Z) :=
          (k, e, file_copy_out s (d_off d) k, set_slot s (fd - FD_BASE) (set_off d (d_off d + k))) in
        if cls =? 1 then fin (if m >=? 2 then short_count m (entry_arg K_READ en) else m)
        else if cls =? 2 then (0, e, [], s)
        else if cls =? 3 then (-1, EIO, [], s)
        else if cls =? 4 then (-1, EINTR, [], s)
        else if (cls =? 5) && nonblock d then (-1, EAGAIN, [], s)
        else fin m
  end.

 
Definition sys_write (s : sysS) (e fd : Z) (src : list Z) (n : Z) (buf_null : bool) : Z * Z * sysS :=
  let (en, s) := tick s K_WRITE in
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    if d_acc d =? O_RDONLY then (-1, EBADF, s)
    else if n >? SSIZE_MAX then (-1, EFAULT, s)
    else if rw_overflows (d_off d) n then (-1, EINVAL, s)
    else
      let cls := entry_class K_WRITE en in
      if n =? 0 then
        if cls =? 2 then (-1, ENOSPC, s)
        else if cls =? 3 then (-1, EIO, s)
        else if cls =? 4 then (-1, EINTR, s)
        else if (cls =? 5) && nonblock d then (-1, EAGAIN, s)
        else (0, e, s)
      else
         
        let pos := if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else m64 (d_off d) in
        if pos >=? INT64_MAX then (-1, EFBIG, s)
        else
          let w := if n <? MAX_RW_COUNT then n else MAX_RW_COUNT in
          let w := if w >? INT64_MAX - pos then INT64_MAX - pos else w in
          if buf_null then (-1, EFAULT, s)
          else
            let fin (k : Z) :=
              let s1 := file_copy_in s pos src k in
              let s2 := if pos + k >? s_size s1 then with_size s1 (pos + k) else s1 in
              (k, e, set_slot s2 (fd - FD_BASE) (set_off d (pos + k))) in
            if cls =? 1 then fin (if w >=? 2 then short_count w (entry_arg K_WRITE en) else w)
            else if cls =? 2 then (-1, ENOSPC, s)
            else if cls =? 3 then (-1, EIO, s)
            else if cls =? 4 then (-1, EINTR, s)
            else if (cls =? 5) && nonblock d then (-1, EAGAIN, s)
            else fin w
  end.

 
Definition sys_lseek (s : sysS) (e fd off whence : Z) : Z * Z * sysS :=
  let (en, s) := tick s K_LSEEK in
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    let base := if whence =? SEEK_SET then Some 0 else if whence =? SEEK_CUR then Some (m64 (d_off d))
                else if whence =? SEEK_END then Some (s_size s) else None in
    match base with
    | None => (-1, EINVAL, s)
    | Some b =>
      let nw := s64 (b + m64 off) in
      if nw <? 0 then (-1, EINVAL, s)
      else
        let cls := entry_class K_LSEEK en in
        if cls =? 1 then (-1, ESPIPE, s)
        else if cls =? 2 then (-1, EINVAL, s)
        else (nw, e, set_slot s (fd - FD_BASE) (set_off d nw))
    end
  end.

 
Definition sys_close (s : sysS) (e fd : Z) : Z * Z * sysS :=
  let (en, s) := tick s K_CLOSE in
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    let s := set_slot s (fd - FD_BASE) (mkDesc 0 (d_acc d) (d_status d) (d_cloexec d) (d_off d)) in
    if entry_class K_CLOSE en =? 1 then (-1, EIO, s) else (0, e, s)
  end.

 
Definition sys_fcntl (s : sysS) (e fd cmd arg : Z) : Z * Z * sysS :=
  let (_, s) := tick s K_FCNTL in
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    if cmd =? F_GETFL then (getfl_of d, e, s)
    else if cmd =? F_GETFD then (if d_cloexec d =? 0 then 0 else FD_CLOEXEC, e, s)
    else if cmd =? F_SETFL then
      (0, e, set_slot s (fd - FD_BASE) (mkDesc (d_used d) (d_acc d) (Z.land arg SETFL_BITS) (d_cloexec d) (d_off d)))
    else if cmd =? F_SETFD then
      (0, e, set_slot s (fd - FD_BASE)
               (mkDesc (d_used d) (d_acc d) (d_status d) (b2z (negb (Z.land arg FD_CLOEXEC =? 0))) (d_off d)))
    else (-1, EINVAL, s)
  end.

 
Definition zeros6 : list Z := repeat 0 6.

Definition sysm_reset (s : sysS) : sysS :=
  let s := with_absent (file_truncate s 0) false in
  mkSys (s_absent s) (s_size s) (s_bytes s) (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6.

 
Definition sysm_plan (s : sysS) (kind : Z) (entries : list Z) (n : Z) (null : bool) : sysS :=
  if kind >=? NKINDS then with_plan s (s_tab s) zeros6 zeros6
  else
    let n := if null then 0 else n in
    let n := if n >? PLAN_MAX then PLAN_MAX else n in
    let t := nth (Z.to_nat kind) (s_tab s) [] in
    let t := if n =? 0 then t else upd_range t 0 (firstn (Z.to_nat n) entries) in
    with_plan s (firstn (Z.to_nat kind) (s_tab s) ++ t :: skipn (S (Z.to_nat kind)) (s_tab s))
              (setz (s_len s) kind n) (setz (s_pos s) kind 0).

Definition sysm_calls (s : sysS) (kind : Z) : Z := if kind <? NKINDS then nthz (s_calls s) kind else 0.

 
Definition sysm_file_set (s : sysS) (src : list Z) (n : Z) (null : bool) : Z * sysS :=
  if (n >? FILE_MAX) || (null && negb (n =? 0)) then (-1, s)
  else
    let s := file_truncate (with_absent s false) 0 in
    let s := if n =? 0 then s else with_bytes s (upd_range (s_bytes s) 0 (firstn (Z.to_nat n) src)) in
    (0, with_size s n).

 
Definition sysm_file_get (s : sysS) (cap : Z) (null : bool) : Z * list Z :=
  let n := if s_absent s then 0 else s_size s in
  let n := if n >? cap then cap else n in
  if null then (0, []) else (n, if n =? 0 then [] else file_copy_out s 0 n).

Definition sysm_file_size (s : sysS) : Z := if s_absent s then 0 else s_size s.
Definition sysm_file_present (s : sysS) : Z := if s_absent s then 0 else 1.



Definition FNV_OFFSET : Z := 1469598103934665603.
Definition FNV_PRIME : Z := 1099511628211.
Fixpoint fnv1a (h : Z) (bs : list Z) : Z :=
  match bs with [] => h | b :: r => fnv1a (m64 (Z.lxor h b * FNV_PRIME)) r end.
Definition sysm_file_digest (s : sysS) : Z :=
  let n := if s_absent s then 0 else zmin (s_size s) FILE_MAX in
  fnv1a FNV_OFFSET (slice (s_bytes s) 0 n).

Definition sysm_unlink (s : sysS) : Z * sysS :=
  if s_absent s || negb (nfds_open s =? 0) then (-1, s)
  else (0, with_absent (file_truncate s 0) true).

Definition sysm_open (s : sysS) (e flags : Z) : Z * Z * sysS :=
  let err := open_check s flags in
  if negb (err =? 0) then (-1, err, s) else let (fd, s) := open_commit s flags in (fd, e, s).

Definition sysm_close (s : sysS) (e fd : Z) : Z * Z * sysS :=
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d => (0, e, set_slot s (fd - FD_BASE) (mkDesc 0 (d_acc d) (d_status d) (d_cloexec d) (d_off d)))
  end.

Definition sysm_nfds (s : sysS) : Z := nfds_open s.

 
Definition sysm_fd_info (s : sysS) (fd : Z) : Z * option (Z * Z * Z) :=
  match desc_of s fd with
  | None => (-1, None)
  | Some d => (0, Some (d_off d, getfl_of d, d_cloexec d))
  end.

 
 
Definition sys_wf (s : sysS) : Prop :=
  length (s_bytes s) = Z.to_nat FILE_MAX /\ Forall (fun b => 0 <= b < 256) (s_bytes s) /\
  length (s_fds s) = Z.to_nat NFD /\
  length (s_tab s) = Z.to_nat NKINDS /\ Forall (fun t => length t = Z.to_nat PLAN_MAX /\ Forall (fun b => 0 <= b < 256) t) (s_tab s) /\
  length (s_len s) = 6%nat /\ length (s_pos s) = 6%nat /\ length (s_calls s) = 6%nat /\
  0 <= s_size s < 2 ^ 64 /\
  

  Forall (fun v => 0 <= v <= PLAN_MAX) (s_len s) /\
  Forall (fun v => 0 <= v < 2 ^ 32) (s_pos s) /\ Forall (fun v => 0 <= v < 2 ^ 32) (s_calls s) /\
  Forall (fun d => - 2 ^ 31 <= d_used d < 2 ^ 31 /\ - 2 ^ 31 <= d_acc d < 2 ^ 31 /\
                   - 2 ^ 31 <= d_status d < 2 ^ 31 /\ - 2 ^ 31 <= d_cloexec d < 2 ^ 31 /\
                   - 2 ^ 63 <= d_off d < 2 ^ 63) (s_fds s).

 
 
Definition sys_zero : sysS :=
  mkSys false 0 (repeat 0 (Z.to_nat FILE_MAX)) (repeat desc_zero (Z.to_nat NFD))
        (repeat (repeat 0 (Z.to_nat PLAN_MAX)) (Z.to_nat NKINDS)) zeros6 zeros6 zeros6.



Definition sys_inv (s : sysS) : Prop :=
  (forall i, s_size s <= i < FILE_MAX -> nthz (s_bytes s) i = 0) /\
  Forall (fun d => 0 <= d_off d < 2 ^ 63 /\ (d_used d = 0 \/ d_used d = 1)) (s_fds s) /\
  Forall (fun l => 0 <= l <= PLAN_MAX) (s_len s).
