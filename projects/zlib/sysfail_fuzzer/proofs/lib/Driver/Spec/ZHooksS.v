(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export ZHooksD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

 
 
 
Record gzhooks (G : Type) : Type := mkGzHooks {
  gh_z : zhooks G;                                        
  gh_malloc : Z -> SM G (option (Prog.blk * (Z -> Z)));   
  gh_free : Prog.blk -> SM G unit;                        
  gh_open : list Z -> Z -> Z -> SM G Z;                   
  gh_read : Z -> Z -> SM G (Z * list Z);                  
  gh_write : Z -> list Z -> SM G Z;                       
  gh_lseek : Z -> Z -> Z -> SM G Z;                       
  gh_close : Z -> SM G Z;                                 
  gh_fcntl : Z -> Z -> Z -> SM G Z;                       
  gh_errno : SM G Z;                                      
  gh_set_errno : Z -> SM G unit                          

}.
Arguments mkGzHooks {G}.
Arguments gh_z {G}.  Arguments gh_malloc {G}.  Arguments gh_free {G}.
Arguments gh_open {G}.  Arguments gh_read {G}.  Arguments gh_write {G}.
Arguments gh_lseek {G}.  Arguments gh_close {G}.  Arguments gh_fcntl {G}.
Arguments gh_errno {G}.  Arguments gh_set_errno {G}.

 
 
 
 
Record zgS : Type := mkGS {
  gs_tick : Z; gs_sched32 : Z; gs_cfg : list Z;
  gs_sys : SysState.sysS; gs_errno : Z;
  gs_log : list zev }.

Section HooksS.
  


  Definition gs_with (g : zgS) (t : Z) (s : SysState.sysS) (e : Z) (l : list zev) : zgS :=
    mkGS t (gs_sched32 g) (gs_cfg g) s e l.

   
  Definition tramp_alloc (req : Z) (garb : Z -> Z -> Z) : SM zgS (option (Prog.blk * (Z -> Z))) := fun g =>
    let i := gs_tick g in
    let t1 := m32 (i + 1) in
    if aef_bit (gs_sched32 g) (sched_ext (gs_cfg g)) i
    then Prog.MRet (None, gs_with g t1 (gs_sys g) ENOMEM (ZD i :: gs_log g))
    else Prog.MRet (Some (Z.to_N i, garb i), gs_with g t1 (gs_sys g) (gs_errno g) (ZA (Z.to_N i) req :: gs_log g)).
  Definition tramp_free (b : Prog.blk) : SM zgS unit := fun g =>
    Prog.MRet (tt, gs_with g (gs_tick g) (gs_sys g) (gs_errno g) (ZF b :: gs_log g)).
  Definition sys_step {A} (f : SysState.sysS -> Z -> A * Z * SysState.sysS) : SM zgS A := fun g =>
    let '(r, e', s') := f (gs_sys g) (gs_errno g) in Prog.MRet (r, gs_with g (gs_tick g) s' e' (gs_log g)).
  Definition sys_read_step (fd n : Z) : SM zgS (Z * list Z) := fun g =>
    let '(((r, e'), bs), s') := SysState.sys_read (gs_sys g) (gs_errno g) fd n false in
    Prog.MRet ((r, bs), gs_with g (gs_tick g) s' e' (gs_log g)).

   
  Definition hooksS (garb : Z -> Z -> Z) : gzhooks zgS :=
    mkGzHooks
      (mkHooks (fun items size => tramp_alloc (req_zc items size) garb) tramp_free)
      (fun size => tramp_alloc size garb)
      tramp_free
      (fun _path fl _md => sys_step (fun s e => SysState.sys_open s e fl))
      (fun fd n => sys_read_step fd n)
      (fun fd bs => sys_step (fun s e => SysState.sys_write s e fd bs (zlength bs) false))
      (fun fd off wh => sys_step (fun s e => SysState.sys_lseek s e fd off wh))
      (fun fd => sys_step (fun s e => SysState.sys_close s e fd))
      (fun fd cmd arg => sys_step (fun s e => SysState.sys_fcntl s e fd cmd arg))
      (fun g => Prog.MRet (gs_errno g, g))
      (fun v g => Prog.MRet (tt, gs_with g (gs_tick g) (gs_sys g) v (gs_log g))).

   
   
   
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation ZMD := (DslMonad.MD St ptr zt zobj).

   
  Definition gs0 (d : DState.dstate ptr zt zobj) : zgS :=
    mkGS (d_alloc_n d) (d_sched32 d) (d_cfg d) (zt_sys (d_t d)) (zt_errno (d_t d)) [].

  Definition zliftS {A} (garb : Z -> Z -> Z) (m : gzhooks zgS -> SM zgS A) : ZMD A :=
    d <- getD ;;
    match m (hooksS garb) (gs0 d) with
    | Prog.MRet (a, g) =>
        replayD dmalloc dfree (rev (gs_log g)) ;;;
        modify (fun d => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (gs_sys g)) (gs_errno g))) (gs_tick g)) ;;;
        ret a
    | _ => unrD
    end.

  

  Fixpoint has_deny (l : list zev) : bool :=
    match l with [] => false | ZD _ :: _ => true | _ :: r => has_deny r end.
  Definition zliftZC {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : ZMD A :=
    d <- getD ;;
    match m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) with
    | Prog.MRet (a, g) =>
        replayD dmalloc dfree (rev (zg_log g)) ;;;
        modify (fun d => sd_alloc_n d (zg_tick g)) ;;;
        (if has_deny (zg_log g) then modify (fun d => sd_t d (zt_set_errno (d_t d) ENOMEM)) else ret tt) ;;;
        ret a
    | _ => unrD
    end.
End HooksS.
