(*           (J3, the model side of the ASan top:           item 3): side 2's ownership OWN_A over the ASan allocator
   model, RSimD's capacity premise at this instance, and the totality statements of DUA/ModelA's amallocD / afreeD
   (Part D's raw_malloc_STOT / raw_free_STOT analogs) that DUA/PairA's malloc / free pairs rest on. STATEMENTS ONLY.
   r4 (          , cut ONCE on               's FINAL list        =                          , word for word up to
   names; route of note capfit       ; on          Spec/AsanQTot's exact accounting, qshape, achunk_wf):
   - prim_bytes charges a primary request its CLASS size (r3 charged needed_size, which undercounts class memory);
   - caps_okA takes the block cap CNT_CAP; it leaves room for the quarantine's class memory per class (29 / 8 of
     Q_MAX + Q_CACHE,                    ) and for the secondaries' pointer array (QSEC queued secondaries at most);
   - OWN_A adds        's qshape, every chunk achunk_wf (size >= 1, a primary chunk of its request's class, a
     secondary past 64512), the paired blocks' class bytes under PRIM_CAP (free carves at its pre-state, where the
     freed block is still live), and bounds a_nres by CNT_CAP + QSEC + K_CHUNKS_BLOCK in place of sec_room;
   - RXcap_A / amallocD_STOT_stmt ask 1 <= n <= Q_MAX and a block count.
   r3: the kernel side as AFreeK.AKLw over RESV ++ asec_ranges st with AFreeKT.sec_ok RESV st. r2: akeep in OWN_A.
   - OWN_A: AsanQTotM.akeep (addr_ok, awf, qinv, acap, nfresh) of the allocator state; qshape; achunk_wf; a per-class
     cap on the user bytes each primary class has carved [alloc_capA], with mapped within one K_USER_MAP of carved, so
     cls_room holds for every class; the pointer-array cap; the paired class bytes; the kernel agreement; the kernel
     model running; and the owned blocks EXACTLY the live chunks, with their request sizes.
   - amallocD_STOT_stmt / afreeD_STOT_stmt: under OWN_A, PhiPA and the caps, malloc is total, returns Some p, and OWN_A
     grows by (p, n); free of an owned block is total and OWN_A drops it. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB KEv RSim PTotal AsanCtrl
  AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require AFreeK AFreeKT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Open Scope Z_scope.

(** the class room a request of [n] bytes costs: its class size when it is primary, nothing when it is secondary *)
Definition prim_bytes (n : Z) : Z := if is_primary n then size_of_class (class_id (needed_size n)) else 0.
Definition prim_sizesA (X : list (aptr * Z)) : Z := fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X.

(** the per-class carving cap, and mapped within one K_USER_MAP of carved *)
Definition alloc_capA (ALLOC_CAP : Z) (st : astate) : Prop :=
  forall c, 1 <= c <= 31 ->
    c_allocated_user (get_cls st c) <= ALLOC_CAP
    /\ c_mapped_user (get_cls st c) <= c_allocated_user (get_cls st c) + K_USER_MAP.

(** the secondaries the quarantine can hold: each is past 64512 bytes, the queues hold Q_MAX + Q_CACHE bytes at most *)
Definition QSEC : Z := 4178.

(** the caps leave room for the paired class bytes, the quarantine's class memory per class (29 / 8 of its bytes), one
    fresh carve and mapping, and cls_room's margin under UWIN; and for the secondaries' pointer array *)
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
  (* every owned block is within afree's quarantine size (its UCheck 2561 above Q_MAX) *)
  /\ Forall (fun b => snd b <= Q_MAX) X.

(** RSimD's RXcap at this instance (DUA/PairA's RXcap_A): the paired blocks' class bytes plus the request's under
    PRIM_CAP, the request between 1 and afree's Q_MAX (so its later free is total), and one more block within CNT_CAP *)
Definition RXcap_A (X : list (bptr * aptr * Z)) (n : Z) : Prop :=
  fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X + prim_bytes n <= PRIM_CAP /\ 1 <= n <= Q_MAX
  /\ Z.of_nat (length X) + 1 <= CNT_CAP.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(** malloc at side 2 (Part D's raw_malloc_STOT, plus the caps) *)
Definition amallocD_STOT_stmt : Prop :=
  forall (X : list (aptr * Z)) (n : Z) (s : PStateA) (mo : Model),
    caps_okA PRIM_CAP ALLOC_CAP CNT_CAP ->
    OWN_A X s mo -> 1 <= n <= Q_MAX -> prim_sizesA X + prim_bytes n <= PRIM_CAP ->
    Z.of_nat (length X) + 1 <= CNT_CAP ->
    tglob nstep PhiPA (amallocD RESV n s) mo ->
    STOTA (amallocD RESV n s) mo
          (fun r s' mo' => exists p, r = Some p /\ OWN_A ((p, n) :: X) s' mo'
                           /\ psa_so s' = psa_so s /\ m_fds mo' = m_fds mo /\ m_fsys mo' = m_fsys mo).

(** free at side 2 of an owned block (OWN_A keeps its size within afree's Q_MAX) *)
Definition afreeD_STOT_stmt : Prop :=
  forall (X : list (aptr * Z)) (p : aptr) (n : Z) (s : PStateA) (mo : Model),
    caps_okA PRIM_CAP ALLOC_CAP CNT_CAP ->
    OWN_A ((p, n) :: X) s mo ->
    tglob nstep PhiPA (afreeD p s) mo ->
    STOTA (afreeD p s) mo
          (fun _ s' mo' => OWN_A X s' mo' /\ psa_so s' = psa_so s /\ m_fds mo' = m_fds mo /\ m_fsys mo' = m_fsys mo).
End OwnA.
