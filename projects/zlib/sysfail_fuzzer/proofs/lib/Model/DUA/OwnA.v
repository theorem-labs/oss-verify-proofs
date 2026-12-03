(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe Stdio StepB KEv RSim PTotal AsanCtrl
  AsanCtrlProps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require AFreeK AFreeKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ModelX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
Import ListNotations.
Open Scope Z_scope.

 
Definition prim_bytes (n : Z) : Z := if is_primary n then size_of_class (class_id (needed_size n)) else 0.
Definition prim_sizesA (X : list (aptr * Z)) : Z := fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X.

 
Definition alloc_capA (ALLOC_CAP : Z) (st : astate) : Prop :=
  forall c, 1 <= c <= 31 ->
    c_allocated_user (get_cls st c) <= ALLOC_CAP
    /\ c_mapped_user (get_cls st c) <= c_allocated_user (get_cls st c) + K_USER_MAP.

 
Definition QSEC : Z := 4178.



Definition caps_okA (PRIM_CAP ALLOC_CAP CNT_CAP : Z) : Prop :=
  0 <= PRIM_CAP /\ 8 * (PRIM_CAP + K_MAX_SIZE + K_USER_MAP) + 29 * (Q_MAX + Q_CACHE) <= 8 * ALLOC_CAP
  /\ ALLOC_CAP + 2 * K_USER_MAP + 64 <= UWIN
  /\ 0 <= CNT_CAP /\ 8 * (CNT_CAP + QSEC + 2 * K_CHUNKS_BLOCK) <= K_PTRARR_RESERVE.

Section OwnA. Context {rc : runConstT}.
Variable RESV : list (Z * Z).
Variables (PRIM_CAP ALLOC_CAP CNT_CAP : Z).

Definition OWN_A (X : list (aptr * Z)) (s : PStateA) (mo : Model) : Prop :=
  AsanQTotM.akeep (psa_m s) /\ AsanQTot.qshape (psa_m s) /\ Forall AsanQTot.achunk_wf (achunks (psa_m s))
  /\ alloc_capA ALLOC_CAP (psa_m s) /\ a_nres (psa_m s) <= CNT_CAP + QSEC + K_CHUNKS_BLOCK
  /\ prim_sizesA X <= PRIM_CAP
  /\ AFreeK.AKLw (RESV ++ asec_ranges (psa_m s)) mo /\ AFreeKT.sec_ok RESV (psa_m s)
  /\ minv (ModelX.strip mo) /\ m_halted mo = None
  /\ (forall p n, In (p, n) X -> exists ch, (a_live (psa_m s)) !! p = Some ch /\ chunk_size ch = n)
  /\ (forall p ch, (a_live (psa_m s)) !! p = Some ch -> In (p, chunk_size ch) X)
  /\ List.NoDup (map fst X)
   
  /\ Forall (fun b => snd b <= Q_MAX) X.



Definition RXcap_A (X : list (bptr * aptr * Z)) (n : Z) : Prop :=
  fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X + prim_bytes n <= PRIM_CAP /\ 1 <= n <= Q_MAX
  /\ Z.of_nat (length X) + 1 <= CNT_CAP.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

 
Definition amallocD_STOT_stmt : Prop :=
  forall (X : list (aptr * Z)) (n : Z) (s : PStateA) (mo : Model),
    caps_okA PRIM_CAP ALLOC_CAP CNT_CAP ->
    OWN_A X s mo -> 1 <= n <= Q_MAX -> prim_sizesA X + prim_bytes n <= PRIM_CAP ->
    Z.of_nat (length X) + 1 <= CNT_CAP ->
    tglob nstep PhiPA (amallocD RESV n s) mo ->
    STOTA (amallocD RESV n s) mo
          (fun r s' mo' => exists p, r = Some p /\ OWN_A ((p, n) :: X) s' mo'
                           /\ psa_so s' = psa_so s /\ m_fds mo' = m_fds mo /\ m_fsys mo' = m_fsys mo).

 
Definition afreeD_STOT_stmt : Prop :=
  forall (X : list (aptr * Z)) (p : aptr) (n : Z) (s : PStateA) (mo : Model),
    caps_okA PRIM_CAP ALLOC_CAP CNT_CAP ->
    OWN_A ((p, n) :: X) s mo ->
    tglob nstep PhiPA (afreeD p s) mo ->
    STOTA (afreeD p s) mo
          (fun _ s' mo' => OWN_A X s' mo' /\ psa_so s' = psa_so s /\ m_fds mo' = m_fds mo /\ m_fsys mo' = m_fsys mo).
End OwnA.
