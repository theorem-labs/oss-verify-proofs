(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
Import ListNotations.
Open Scope Z_scope.

 
Definition SEEK_SET : Z := 0.  Definition SEEK_CUR : Z := 1.  Definition SEEK_END : Z := 2.
Definition F_GETFD : Z := 1.  Definition F_SETFD : Z := 2.  Definition F_GETFL : Z := 3.  Definition F_SETFL : Z := 4.
Definition FD_CLOEXEC : Z := 1.
 
Definition GZ_STATE_SIZE : Z := 248.

Section GzOpenM.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.

  #[local] Notation sret := ZIface.sret.
  #[local] Notation sbind := ZIface.sbind.

   
  Definition gz_fd_flags (gm : gzmode) (fd : Z) : ZIface.SM G unit :=
    sbind (if gm_nonblock gm
           then sbind (ZHooksS.gh_fcntl hk fd F_GETFL 0) (fun r =>
                  sbind (ZHooksS.gh_fcntl hk fd F_SETFL (Z.lor r O_NONBLOCK)) (fun _ => sret tt))
           else sret tt) (fun _ =>
    if gm_cloexec gm
    then sbind (ZHooksS.gh_fcntl hk fd F_GETFD 0) (fun r =>
           sbind (ZHooksS.gh_fcntl hk fd F_SETFD (Z.lor r FD_CLOEXEC)) (fun _ => sret tt))
    else sret tt).

   
  Definition gz_open_tail (self pblk : N) (path : list Z) (gm : gzmode) (fd : Z) : ZIface.SM G (option gzst) :=
    if gm_mode gm =? GZ_APPEND
    then sbind (ZHooksS.gh_lseek hk fd 0 SEEK_END) (fun _ => sret (Some (gz_opened self pblk path gm fd 0)))
    else if gm_mode gm =? GZ_READ
    then sbind (ZHooksS.gh_lseek hk fd 0 SEEK_CUR) (fun st =>
           sret (Some (gz_opened self pblk path gm fd (if st =? -1 then 0 else st))))
    else sret (Some (gz_opened self pblk path gm fd 0)).

   
  Definition gz_open_m (path : list Z) (fd : Z) (mode : list Z) : ZIface.SM G (option gzst) :=
    sbind (ZHooksS.gh_malloc hk GZ_STATE_SIZE) (fun r =>
    match r with
    | None => sret None
    | Some (self, _) =>
        match gz_mode_of mode with
        | None => sbind (ZHooksS.gh_free hk self) (fun _ => sret None)
        | Some gm =>
            sbind (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1)) (fun r2 =>
            match r2 with
            | None => sbind (ZHooksS.gh_free hk self) (fun _ => sret None)
            | Some (pblk, _) =>
                if fd =? -1
                then sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                       if fd' =? -1
                       then sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                              sbind (ZHooksS.gh_free hk self) (fun _ => sret None))
                       else gz_open_tail self pblk path gm fd')
                else sbind (gz_fd_flags gm fd) (fun _ => gz_open_tail self pblk path gm fd)
            end)
        end
    end).

   
  Definition gzopen_m (path mode : list Z) : ZIface.SM G (option gzst) := gz_open_m path (-1) mode.
End GzOpenM.
