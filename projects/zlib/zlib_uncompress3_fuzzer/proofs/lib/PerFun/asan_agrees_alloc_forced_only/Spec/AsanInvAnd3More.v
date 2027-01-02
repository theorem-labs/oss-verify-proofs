(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanInv.v, SHA-256
   3357381821f73ed4424f762118b2e4201b1ee9df74f78ce301007a5cd445d139 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanBudget.v, SHA-256
   a2c2c14e7339017458817c4869e59126c57b2565e8e88ea2b8122a52b8a0dbc2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanTotalCore.v, SHA-256
   396f0dba944e89bcb2cad817ee79e221c99fb11d5e0d431604d02c2f16d66542 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanNodeSem.v, SHA-256
   1a2af75d10d63a510278fe6c6bcc625cfecc189919007de082093a61e00c6802 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanPlace.v, SHA-256
   45a4b522a5803bd560edbbeb3ef743d8dc125253d003fd005b5e169a06e1247b; 5 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanInvAnd4More.v, SHA-256
   bc7a53028f42652032642ca34ea4e383a6cfe8b91a2c95019f9509474e962d17; 4 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date; comments
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanInvAnd3More.v, SHA-256
   318a4b42af4f542426d9dee0c05397d0a1c5af54215d600f04b4ceecb16a42cf; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them AsanInvAnd3More.<module>: AsanInv,
   AsanBudget, AsanTotalCore, AsanNodeSem. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.Fs LinuxProcessSem.State
  LinuxProcessSem.Specs LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSem.Checks.ExecutableSpecs LinuxProcessSem.Run
  LinuxProcessSem.Checks.Placement.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec Nodes Decode ZifyLit ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require AcctCore
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  BackingAlgebraAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data
  STree
  AsanCtrl AsanCtrlProps RSimProgAnd5More MI_Inv LB_Inv Prelim StdioAnd5More AsanEmbed RSimAnd8More
  AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO.P04 Require
  MmapAndMprotect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require FOCore.

Module AsanInv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import AcctCore.
Import BackingAlgebraAnd2More.BackingAlgebra.
Import AsanCtrl_data.AsanCtrl.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanCtrlProps RSimProgAnd5More.SizeHist.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Definition RES_HI : Z := 0x7fff7000.
Definition ACEIL : Z := 0x7fff7f800000.
Definition ATOP_MAX : Z := 0x7FFFFF800000.
Definition KHIGH : Z := 0x10007fff8000.
Definition LS_LO : Z := 0x7fff7000.
Definition LS_SZ : Z := 0x10000000.
Definition GAP_LO : Z := 0x8fff7000.
Definition GAP_SZ : Z := 0x20000000000.
Definition HS_LO : Z := 0x2008fff7000.
Definition HS_SZ : Z := 0xdfff0001000.
Definition PRIM_SZ : Z := 0x2000011000.
Definition PTR_SZ : Z := 0x800000.
Definition EAGER0 : Z := 2^25.
Definition TOT0 : Z := 2^45.
Definition RTOT0 : Z := 2^30.
Definition LEN0 : Z := 32.

Definition atop_ok (ATOP : Z) : Prop := ACEIL <= ATOP <= ATOP_MAX.
Definition HLIMIT : Z := 0x400000000.

Definition is_prim_of (c : Z) (ch : achunk) : bool := match ch with CPrim c' _ => c' =? c | CSec _ _ _ => false end.
Definition sec_of (ch : achunk) : list (Z * Z) := match ch with CSec mb ms _ => [(mb, ms)] | CPrim _ _ => [] end.

Definition zlen {A} (l : list A) : Z := Z.of_nat (length l).
Definition cntP (c : Z) (l : list achunk) : Z := zlen (List.filter (is_prim_of c) l).
Definition secs (l : list achunk) : list (Z * Z) := flat_map sec_of l.

Definition live_chunks (st : astate) : list achunk := map snd (map_to_list (a_live st)).
Definition qchunks (bs : list abatch) : list achunk := flat_map b_chunks bs.
Definition qbatches (pb : list abatch) (st : astate) : list abatch := pb ++ a_qloc st ++ a_qglob st.
Definition all_chunks (pc : list achunk) (pb : list abatch) (st : astate) : list achunk :=
  pc ++ live_chunks st ++ qchunks (qbatches pb st).
Definition CH (pc : list achunk) (pb : list abatch) (st : astate) : list (Z * Z) := secs (all_chunks pc pb st).

Definition nbatch (c : Z) (bs : list abatch) : Z := if c =? K_BATCH_CLASS then zlen bs else 0.

Fixpoint zsumc (l : list achunk) : Z := match l with [] => 0 | ch :: l' => chunk_size ch + zsumc l' end.
Fixpoint bsum (bs : list abatch) : Z := match bs with [] => 0 | b :: bs' => b_size b + bsum bs' end.

Definition chunk_wf (ATOP : Z) (ch : achunk) : Prop :=
  match ch with
  | CPrim c n => 0 <= n <= 64512 /\ c = class_id (needed_size n)
  | CSec mb ms n => 64512 < n <= 2^30 /\ ms = sec_map_size n /\ mb mod 4096 = 0 /\ 0 < mb
                   /\ (mb + ms <= LS_LO \/ (KHIGH <= mb /\ mb + ms <= ATOP))
  end.

Definition batch_wf (b : abatch) : Prop :=
  b_count b = zlen (b_chunks b) /\ b_count b <= Q_BATCH /\ b_size b = Q_BATCH_BYTES + zsumc (b_chunks b)
  /\ Forall (fun ch => 0 <= chunk_size ch <= Q_MAX) (b_chunks b).


Definition LMAX (c : Z) : Z :=
  if c =? 1 then 32 * (2 * HB + 6) else if c =? 2 then 64 * (HB + 4) else 2^28.
Definition SMAX : Z := HB / 16127 + 4.

Definition LSBYTES : Z := 5 * HB + 4 * 2^30.

Fixpoint secbytes (l : list achunk) : Z :=
  match l with [] => 0 | CSec _ _ n :: l' => n + secbytes l' | CPrim _ _ :: l' => secbytes l' end.

Definition live_budget (st : astate) : Prop :=
  (forall c, 1 <= c <= 31 -> size_of_class c * cntP c (live_chunks st) <= LMAX c)
  /\ zlen (secs (live_chunks st)) <= SMAX
  /\ secbytes (live_chunks st) <= LSBYTES.


Definition UNUSED_MAX : Z := 3 * K_USER_MAP.

Definition cls_inv (pc : list achunk) (pb : list abatch) (st : astate) (c : Z) : Prop :=
  let r := get_cls st c in
  0 <= c_allocated_user r /\ c_allocated_user r <= c_mapped_user r /\ c_mapped_user r <= K_FREEARR_OFF
  /\ c_mapped_user r - c_allocated_user r <= 2 * K_USER_MAP
  /\ c_mapped_user r mod K_USER_MAP = 0
  /\ 0 <= c_mapped_free_array r <= K_FREEARR_MAX /\ c_mapped_free_array r mod K_FREEARR_MAP = 0
  /\ 0 <= c_num_freed r /\ 0 <= c_count r <= max_count st c
  /\ c_allocated_user r = size_of_class c * (cntP c (all_chunks pc pb st) + nbatch c (qbatches pb st) + c_count r + c_num_freed r)
  /\ size_of_class c * (c_count r + c_num_freed r) <= UNUSED_MAX
  /\ c_mapped_free_array r <= K_FREEARR_MAP.

Definition AINV (ATOP : Z) (pc : list achunk) (pb : list abatch) (st : astate) : Prop :=
  (forall c, 1 <= c <= 31 -> cls_inv pc pb st c)
  /\ Forall (chunk_wf ATOP) (all_chunks pc pb st)
  /\ Forall batch_wf (qbatches pb st)
  /\ a_qloc_bytes st = bsum (a_qloc st) /\ a_qglob_bytes st = bsum (a_qglob st)
  /\ a_nsec st = zlen (CH pc pb st)
  /\ (a_nres st = 0 \/ a_nres st = K_CHUNKS_BLOCK)
  /\ (forall id ch, (a_live st) !! id = Some ch -> (id < a_next st)%N)
  /\ a_space_beg st mod 65536 = 0 /\ 0 < a_space_beg st /\ a_ptr_array st mod 4096 = 0 /\ 0 < a_ptr_array st
  /\ live_budget st.


Definition went (e : Z * Z) : word * word := (Z_to_bv 64 (fst e), Z_to_bv 64 (snd e)).

Definition Pm (mo : Model) (x : Z) : bool := negb (covered (vm_noaccess (m_vmmaps mo) ++ m_vm_lazy mo) x).

Definition wsep (p q : word * word) : Prop :=
  bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q) \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).
Inductive seps : list (word * word) -> Prop :=
| seps_nil : seps []
| seps_cons : forall p l, Forall (wsep p) l -> seps l -> seps (p :: l).

Definition entry_ok (ATOP : Z) (e : word * word) : Prop :=
  0 < bv_unsigned (snd e) /\ bv_unsigned (fst e) mod 4096 = 0 /\ bv_unsigned (snd e) mod 4096 = 0
  /\ bv_unsigned (fst e) + bv_unsigned (snd e) <= ATOP.

Definition CLASSES : list Z := map Z.of_nat (seq 1 31).
Definition csum (f : aclass -> Z) (st : astate) : Z := fold_right (fun c acc => f (get_cls st c) + acc) 0 CLASSES.
Definition cls_mapped_bytes' (r : aclass) : Z := c_mapped_user r + c_mapped_free_array r.
Definition commit_bytes (st : astate) : Z := csum cls_mapped_bytes' st + 8 * a_nres st.


Definition rcov (P : list (word * word)) (iv : Z * Z) : Prop :=
  exists e, In e P /\ bv_unsigned (fst e) <= fst iv /\ snd iv <= bv_unsigned (fst e) + bv_unsigned (snd e).

Definition START (RESV : list (Z * Z)) (ATOP : Z) (L0 R : list (word * word)) (st : astate) : Prop :=
  (exists pb0, In (went (pb0, PRIM_SZ)) L0 /\ pb0 <= a_space_beg st /\ a_space_beg st + 2^37 + 2^12 <= pb0 + PRIM_SZ
               /\ KHIGH <= pb0 /\ pb0 + PRIM_SZ <= ATOP)
  /\ In (went (a_ptr_array st, PTR_SZ)) L0 /\ a_ptr_array st + PTR_SZ <= ATOP
  /\ region_free R (Z_to_bv 64 (a_ptr_array st)) (Z_to_bv 64 PTR_SZ) = true
  /\ In (went (LS_LO, LS_SZ)) L0 /\ In (went (GAP_LO, GAP_SZ)) L0 /\ In (went (HS_LO, HS_SZ)) L0
  /\ zlen L0 <= LEN0 /\ live_bytes L0 <= TOT0
  /\ Forall (rcov (R ++ L0)) RESV.

Definition AMI (RESV : list (Z * Z)) (ATOP : Z) (ch : list (Z * Z)) (st : astate) (mo : Model) : Prop :=
  m_vm_materialized mo = []
  /\ HLIMIT <= vm_limit (m_vmmaps mo)
  (* the reserved list also holds the vDSO pair, far above RES_HI, so "every reserved range ends below RES_HI" no longer
     holds at the hand-off. In its place, lps Common's own fact (cs_ok co_mres): every map is apart from every reserved
     range. *)
  /\ Forall (fun iv => Forall (wsep iv) (vm_reserved (m_vmmaps mo))) (vm_maps (m_vmmaps mo))
  /\ zlen (vm_reserved (m_vmmaps mo)) <= LEN0 /\ live_bytes (vm_reserved (m_vmmaps mo)) <= RTOT0
  /\ Forall (entry_ok ATOP) (vm_maps (m_vmmaps mo))
  /\ ivs_wf (vm_noaccess (m_vmmaps mo))
  /\ ivs_wf (m_vm_lazy mo)
  /\ seps (vm_maps (m_vmmaps mo))
  /\ (atop_ok ATOP /\ alloc_top (m_vmmaps mo) = ATOP)
  /\ exists L0, Permutation (vm_maps (m_vmmaps mo)) (L0 ++ map went ch)
       /\ START RESV ATOP L0 (vm_reserved (m_vmmaps mo)) st
       /\ sum_count (Pm mo) L0 <= EAGER0 + commit_bytes st.

Definition grant_model (mo : Model) (z nZ : Z) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps mo)) ((Z_to_bv 64 z, Z_to_bv 64 nZ) :: vm_maps (m_vmmaps mo))
                 (vm_noaccess (m_vmmaps mo)) (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo))
                 (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))) mo.

Definition fixed_model (mo : Model) (flags addr nZ : Z) : Model :=
  with_mmap_replacement (Z_to_bv 64 flags) (Z_to_bv 64 addr) (Z_to_bv 64 nZ)
     (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 addr) (Z_to_bv 64 nZ)) mo).

Definition munmap_model (mo : Model) (addr nZ : Z) : Model :=
  with_mmap_destroyed (Z_to_bv 64 addr) (Z_to_bv 64 nZ)
     (mkVmMapsFull (vm_reserved (m_vmmaps mo)) (map_remove (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr))
        (maps_subtract (vm_noaccess (m_vmmaps mo)) addr (addr + nZ))
        (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo))
        (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))) mo.


Definition INV (RESV : list (Z * Z)) (ATOP : Z) (pc : list achunk) (pb : list abatch) (st : astate) (mo : Model) : Prop :=
  AINV ATOP pc pb st /\ AMI RESV ATOP (CH pc pb st) st mo.


Lemma all_chunks_put : forall pc pb c r st, all_chunks pc pb (put_cls c r st) = all_chunks pc pb st. Proof. reflexivity. Qed.
Lemma qbatches_put : forall pb c r st, qbatches pb (put_cls c r st) = qbatches pb st. Proof. reflexivity. Qed.
Lemma CH_put : forall pc pb c r st, CH pc pb (put_cls c r st) = CH pc pb st. Proof. reflexivity. Qed.
Lemma all_chunks_init_cache : forall pc pb st, all_chunks pc pb (init_cache st) = all_chunks pc pb st.
Proof. intros. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Lemma qbatches_init_cache : forall pb st, qbatches pb (init_cache st) = qbatches pb st.
Proof. intros. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Lemma CH_init_cache : forall pc pb st, CH pc pb (init_cache st) = CH pc pb st.
Proof. intros. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Lemma all_chunks_set_nsec : forall pc pb v st, all_chunks pc pb (set_nsec v st) = all_chunks pc pb st. Proof. reflexivity. Qed.

Lemma In_CLASSES : forall c, In c CLASSES <-> 1 <= c <= 31.
Proof.
  intros c. unfold CLASSES. rewrite in_map_iff. split.
  - intros (n & <- & Hn). apply in_seq in Hn. lia.
  - intros Hc. exists (Z.to_nat c). split; [lia|]. apply in_seq. lia.
Qed.
Lemma NoDup_CLASSES : List.NoDup CLASSES.
Proof. unfold CLASSES. apply (List.NoDup_map_NoDup_ForallPairs Z.of_nat). intros x y Hx Hy E. lia. apply List.seq_NoDup. Qed.

Lemma fold_csum_ext : forall (f : aclass -> Z) st st' l,
  (forall c, In c l -> get_cls st' c = get_cls st c) ->
  fold_right (fun c acc => f (get_cls st' c) + acc) 0 l = fold_right (fun c acc => f (get_cls st c) + acc) 0 l.
Proof.
  induction l as [|c l IH]; intros H; cbn; [reflexivity|]. rewrite H by (left; reflexivity). rewrite IH; [reflexivity|]. intros; apply H; right; assumption.
Qed.

Lemma fold_csum_put : forall (f : aclass -> Z) st c r l,
  List.NoDup l -> In c l ->
  fold_right (fun c' acc => f (get_cls (put_cls c r st) c') + acc) 0 l
  = fold_right (fun c' acc => f (get_cls st c') + acc) 0 l - f (get_cls st c) + f r.
Proof.
  induction l as [|c0 l IH]; intros Hnd Hin; [destruct Hin|]. cbn. inversion Hnd; subst.
  destruct Hin as [->|Hin].
  - rewrite get_put_eq. rewrite (fold_csum_ext f st (put_cls c r st)); [lia|]. intros c' Hc'. apply get_put_ne. congruence.
  - rewrite get_put_ne by congruence. rewrite IH by assumption. lia.
Qed.

Lemma csum_put : forall f st c r, 1 <= c <= 31 -> csum f (put_cls c r st) = csum f st - f (get_cls st c) + f r.
Proof. intros. unfold csum. apply fold_csum_put; [apply NoDup_CLASSES| apply In_CLASSES; lia]. Qed.

Lemma csum_init_cache : forall f st, csum f (init_cache st) = csum f st.
Proof. intros. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.

Lemma commit_bytes_put : forall st c r, 1 <= c <= 31 ->
  commit_bytes (put_cls c r st) = commit_bytes st - cls_mapped_bytes' (get_cls st c) + cls_mapped_bytes' r.
Proof. intros. unfold commit_bytes. rewrite csum_put by assumption. cbn [a_nres put_cls set_cls]. lia. Qed.
Lemma commit_bytes_init_cache : forall st, commit_bytes (init_cache st) = commit_bytes st.
Proof. intros. unfold commit_bytes. rewrite csum_init_cache. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.

Lemma zlen_app : forall {A} (l1 l2 : list A), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros. unfold zlen. rewrite length_app. lia. Qed.
Lemma zlen_cons : forall {A} (x : A) l, zlen (x :: l) = 1 + zlen l.
Proof. intros. unfold zlen. cbn [length]. lia. Qed.
Lemma zlen_nil : forall {A}, zlen (@nil A) = 0. Proof. reflexivity. Qed.
Lemma zlen_nonneg : forall {A} (l : list A), 0 <= zlen l. Proof. intros. unfold zlen. lia. Qed.

Lemma cntP_app : forall c l1 l2, cntP c (l1 ++ l2) = cntP c l1 + cntP c l2.
Proof. intros. unfold cntP. rewrite filter_app. apply zlen_app. Qed.
Lemma cntP_cons : forall c ch l, cntP c (ch :: l) = (if is_prim_of c ch then 1 else 0) + cntP c l.
Proof. intros. unfold cntP. cbn [List.filter]. destruct (is_prim_of c ch); [rewrite zlen_cons|]; lia. Qed.
Lemma cntP_nil : forall c, cntP c [] = 0. Proof. reflexivity. Qed.
Lemma cntP_nonneg : forall c l, 0 <= cntP c l. Proof. intros. unfold cntP. apply zlen_nonneg. Qed.
Lemma secs_app : forall l1 l2, secs (l1 ++ l2) = secs l1 ++ secs l2.
Proof. intros. unfold secs. apply flat_map_app. Qed.
Lemma secs_cons : forall ch l, secs (ch :: l) = sec_of ch ++ secs l. Proof. reflexivity. Qed.
Lemma qchunks_app : forall b1 b2, qchunks (b1 ++ b2) = qchunks b1 ++ qchunks b2.
Proof. intros. unfold qchunks. apply flat_map_app. Qed.
Lemma qchunks_cons : forall b bs, qchunks (b :: bs) = b_chunks b ++ qchunks bs. Proof. reflexivity. Qed.
Lemma zsumc_app : forall l1 l2, zsumc (l1 ++ l2) = zsumc l1 + zsumc l2.
Proof. induction l1; intros; cbn; [lia|]. rewrite IHl1. lia. Qed.
Lemma bsum_app : forall l1 l2, bsum (l1 ++ l2) = bsum l1 + bsum l2.
Proof. induction l1; intros; cbn; [lia|]. rewrite IHl1. lia. Qed.

Lemma filter_perm : forall {A} (f : A -> bool) l l', Permutation l l' -> Permutation (List.filter f l) (List.filter f l').
Proof.
  intros A f l l' HP. induction HP; cbn.
  - constructor.
  - destruct (f x); [apply perm_skip|]; assumption.
  - destruct (f x), (f y); try apply perm_swap; try apply perm_skip; apply Permutation_refl.
  - eapply Permutation_trans; eassumption.
Qed.
Lemma cntP_perm : forall c l l', Permutation l l' -> cntP c l = cntP c l'.
Proof. intros. unfold cntP, zlen. rewrite (Permutation_length (filter_perm (is_prim_of c) l l' H)). reflexivity. Qed.
Lemma secs_perm : forall l l', Permutation l l' -> Permutation (secs l) (secs l').
Proof. intros. unfold secs. apply Permutation_flat_map. assumption. Qed.
Lemma zsumc_perm : forall l l', Permutation l l' -> zsumc l = zsumc l'.
Proof. intros l l' HP. induction HP; cbn; lia. Qed.

Lemma live_chunks_insert : forall st id ch,
  (a_live st) !! id = None ->
  Permutation (live_chunks (set_live (<[id := ch]> (a_live st)) st)) (ch :: live_chunks st).
Proof.
  intros st id ch Hn. unfold live_chunks. cbn [a_live set_live].
  change (ch :: map snd (map_to_list (a_live st))) with (map snd ((id, ch) :: map_to_list (a_live st))).
  apply Permutation_map. apply map_to_list_insert. exact Hn.
Qed.
Lemma live_chunks_delete : forall st id ch,
  (a_live st) !! id = Some ch ->
  Permutation (live_chunks st) (ch :: live_chunks (set_live (delete id (a_live st)) st)).
Proof.
  intros st id ch Hs. unfold live_chunks. cbn [a_live set_live].
  change (ch :: map snd (map_to_list (delete id (a_live st)))) with (map snd ((id, ch) :: map_to_list (delete id (a_live st)))).
  apply Permutation_map. symmetry. apply map_to_list_delete. exact Hs.
Qed.

Lemma sum_count_cons : forall P e l, sum_count P (e :: l) = iv_count P e + sum_count P l. Proof. reflexivity. Qed.
Lemma sum_count_perm : forall P l l', Permutation l l' -> sum_count P l = sum_count P l'.
Proof. intros P l l' HP. induction HP; rewrite ?sum_count_cons; lia. Qed.
Lemma iv_count_le_S : forall P e, iv_count P e <= S e.
Proof. intros. unfold iv_count. pose proof (zcount_le_len P (B e) (Z.to_nat (S e))). pose proof (S_range e). lia. Qed.
Lemma sum_count_le_live : forall P l, sum_count P l <= live_bytes l.
Proof.
  intros P l. rewrite live_bytes_sum_count. induction l; rewrite ?sum_count_cons; [cbn; lia|].
  pose proof (iv_count_le_S P a). unfold iv_count at 2. unfold iv_count in H. rewrite zcount_const_true.
  pose proof (S_range a). rewrite Z2Nat.id by lia. cbn [sum_count] in *. unfold iv_count in *. rewrite ?zcount_const_true in IHl. lia.
Qed.
Lemma sum_count_ext_on : forall P Q l,
  (forall e x, In e l -> B e <= x < B e + S e -> P x = Q x) -> sum_count P l = sum_count Q l.
Proof.
  intros P Q l H. induction l as [|e l IH]; [reflexivity|]. rewrite !sum_count_cons.
  rewrite IH by (intros e' x' He' Hx'; apply (H e' x'); [right|]; assumption).
  unfold iv_count. rewrite (zcount_ext P Q); [lia|]. intros x Hx. apply (H e); [left; reflexivity|].
  pose proof (S_range e). rewrite Z2Nat.id in Hx by lia. lia.
Qed.
Lemma sum_count_sub : forall P l1 l2, sum_count P l1 <= sum_count P (l1 ++ l2).
Proof. intros. rewrite sum_count_app. pose proof (sum_count_nonneg P l2). lia. Qed.

Lemma wsep_sym : forall p q, wsep p q -> wsep q p. Proof. unfold wsep. intros; lia. Qed.
Lemma seps_perm : forall l l', Permutation l l' -> seps l -> seps l'.
Proof.
  intros l l' HP. induction HP; intros Hs.
  - constructor.
  - inversion Hs; subst. constructor; [| auto]. eapply Permutation_Forall; eauto.
  - inversion Hs; subst. inversion H2; subst. apply Forall_cons_iff in H1 as [Hxy Hl].
    constructor. { constructor; [apply wsep_sym; exact Hxy| exact H3]. } constructor; assumption.
  - auto.
Qed.
Lemma seps_cons_inv : forall p l, seps (p :: l) -> Forall (wsep p) l /\ seps l.
Proof. intros p l H. inversion H; auto. Qed.
Lemma region_free_wsep : forall l (a n : word),
  region_free l a n = true -> Forall (wsep (a, n)) l.
Proof.
  induction l as [|[b s] l IH]; intros a n H; [constructor|].
  cbn [region_free] in H. apply andb_true_iff in H as [H1 H2]. constructor; [|apply IH; exact H2].
  apply negb_true_iff in H1. unfold iv_overlap in H1. unfold wsep. cbn [fst snd].
  apply andb_false_iff in H1 as [H1|H1]; apply Z.ltb_ge in H1; lia.
Qed.

Lemma overlap_sum_contained : forall l e lo hi,
  seps l -> In e l -> B e <= lo -> hi <= B e + S e -> lo <= hi ->
  overlap_sum l lo hi <= hi - lo.
Proof.
  intros l e lo hi Hs Hin H1 H2 Hlh. apply in_split in Hin as (l1 & l2 & ->).
  unfold overlap_sum. rewrite sum_count_app, sum_count_cons.
  assert (Z0 : forall l', Forall (wsep e) l' -> sum_count (in_rng lo hi) l' = 0).
  { intros l' Hf. induction l' as [|q l' IH]; [reflexivity|]. rewrite sum_count_cons. apply Forall_cons_iff in Hf as [Hq Hf].
    rewrite IH by exact Hf. fold (iv_count (in_rng lo hi) q). rewrite iv_count_in_rng_disjoint; [lia|].
    unfold wsep, B, S in *. lia. }
  pose proof (seps_perm _ _ (Permutation_sym (Permutation_middle l1 l2 e)) Hs) as Hs'.
  apply seps_cons_inv in Hs' as [Hf _]. apply Forall_app in Hf as [Hf1 Hf2].
  rewrite (Z0 l1 Hf1), (Z0 l2 Hf2). pose proof (iv_count_in_rng_le e lo hi Hlh). lia.
Qed.

Lemma map_remove_perm : forall l (b s : word) l2,
  Permutation l ((b, s) :: l2) -> seps l -> 0 < bv_unsigned s -> Forall (fun e => 0 < bv_unsigned (snd e)) l2 ->
  Permutation (map_remove l b) l2.
Proof.
  intros l b s l2 HP Hs Hpos Hall.
  unfold map_remove. rewrite (filter_perm _ _ _ HP). cbn [List.filter fst]. rewrite bv_eqb_refl. cbn [negb].
  pose proof (seps_perm _ _ HP Hs) as Hs'. apply seps_cons_inv in Hs' as [Hf _].
  assert (E : List.filter (fun p : word * word => negb (bv_eqb (fst p) b)) l2 = l2).
  { clear HP Hs. induction l2 as [|[b' s'] l2 IH]; [reflexivity|]. apply Forall_cons_iff in Hf as [H1 Hf]. apply Forall_cons_iff in Hall as [H2 Hall].
    cbn [List.filter fst]. destruct (bv_eqb b' b) eqn:E.
    - exfalso. apply bv_eqb_eq in E. subst b'. unfold wsep in H1. cbn [fst snd] in H1, H2. lia.
    - cbn [negb]. rewrite IH; auto. }
  rewrite E. apply Permutation_refl.
Qed.

Lemma map_contains_In : forall l e (a n : word),
  In e l -> bv_unsigned (fst e) <= bv_unsigned a -> bv_unsigned a + bv_unsigned n <= bv_unsigned (fst e) + bv_unsigned (snd e) ->
  map_contains l a n = true.
Proof.
  intros l e a n Hin H1 H2. unfold map_contains. apply existsb_exists. exists e. split; [exact Hin|].
  apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Section AMIT.
Variable RESV : list (Z * Z).
Variable ATOP : Z.
Local Notation AMI' := (AMI RESV ATOP).

Lemma AMI_with_fds : forall ch st f mo, AMI' ch st (with_fds f mo) <-> AMI' ch st mo.
Proof. intros. unfold AMI, Pm. cbn. tauto. Qed.

Lemma AMI_atop : forall ch st mo, AMI' ch st mo -> atop_ok ATOP /\ alloc_top (m_vmmaps mo) = ATOP.
Proof. intros ch st mo (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & _). exact MT. Qed.

Lemma AMI_mono : forall ch st st' mo,
  AMI' ch st mo -> a_space_beg st' = a_space_beg st -> a_ptr_array st' = a_ptr_array st ->
  commit_bytes st <= commit_bytes st' -> AMI' ch st' mo.
Proof.
  intros ch st st' mo H Hsb Hpa Hcb. unfold AMI in *.
  destruct H as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HP & HS & HB).
  repeat (split; [assumption|]). exists L0. split; [exact HP|]. split.
  - unfold START in *. rewrite Hsb, Hpa. exact HS.
  - lia.
Qed.

Lemma AMI_ivs_wf : forall ch st mo, AMI' ch st mo -> model_ivs_wf mo.
Proof.
  intros ch st mo (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & [[T1 T2] T3] & _).
  unfold ACEIL, ATOP_MAX in T1, T2.
  split; [|split; [|split]].
  - intros q Hq. unfold iv_wf, B, S. destruct (proj1 (Forall_forall _ _) M6 q Hq) as (_ & _ & _ & Hhi). lia.
  - exact M7.
  - exact M8.
  - unfold BackingAlgebraAnd2More.AsanCeil.init_sp_ok. unfold alloc_top, stack_max_size in T3. unfold sp_window_lo. lia.
Qed.

Lemma nonlazy_sum_count : forall mo, m_vm_materialized mo = [] -> model_ivs_wf mo ->
  nonlazy_bytes mo = sum_count (Pm mo) (vm_maps (m_vmmaps mo)).
Proof.
  intros mo Hm Hwf. pose proof (vm_backing_used_sem mo Hwf) as E. rewrite vm_backing_used_split, Hm in E. cbn [length Z.of_nat] in E.
  unfold Pm. lia.
Qed.

Fixpoint zsum2 (l : list (Z * Z)) : Z := match l with [] => 0 | e :: l' => snd e + zsum2 l' end.

Lemma live_bytes_went : forall ch, Forall (fun e => 0 <= snd e < 2^64) ch -> live_bytes (map went ch) = zsum2 ch.
Proof.
  induction ch as [|[mb ms] ch IH]; intros Hf; [reflexivity|]. apply Forall_cons_iff in Hf as [H1 Hf]. cbn [map zsum2 snd fst] in *.
  change (live_bytes (went (mb, ms) :: map went ch)) with (bv_unsigned (snd (went (mb, ms))) + live_bytes (map went ch)).
  cbn [snd went fst]. rewrite unsigned_lit by lia. rewrite IH by exact Hf. reflexivity.
Qed.

Lemma AMI_nonlazy_bound : forall ch st mo,
  AMI' ch st mo -> Forall (fun e => 0 <= snd e < 2^64) ch ->
  nonlazy_bytes mo <= EAGER0 + commit_bytes st + zsum2 ch.
Proof.
  intros ch st mo H Hch. pose proof (AMI_ivs_wf _ _ _ H) as Hwf.
  destruct H as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HP & HS & HB).
  rewrite (nonlazy_sum_count mo M1 Hwf). rewrite (sum_count_perm _ _ _ HP), sum_count_app.
  pose proof (sum_count_le_live (Pm mo) (map went ch)). rewrite live_bytes_went in H by exact Hch. lia.
Qed.

Lemma region_free_app : forall l1 l2 (a n : word), region_free (l1 ++ l2) a n = region_free l1 a n && region_free l2 a n.
Proof. induction l1 as [|[b s] l1 IH]; intros; cbn; [reflexivity|]. rewrite IH. apply andb_assoc. Qed.

Lemma AMI_grant : forall ch st mo z nZ,
  AMI' ch st mo ->
  z mod 4096 = 0 -> 0 < z -> z + nZ <= ATOP -> nZ mod 4096 = 0 -> 0 < nZ ->
  region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 nZ) = true ->
  AMI' ((z, nZ) :: ch) st (grant_model mo z nZ).
Proof.
  intros ch st mo z nZ H Hal Hz Hce Hnl Hn Hrf.
  destruct H as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HP & HS & HB).
  pose proof MT as [[T1 T2] T3]. unfold ACEIL, ATOP_MAX in T1, T2.
  unfold AMI, grant_model. cbn -[Z.add Z.mul Z.pow Z_to_bv bv_unsigned sum_count Pm live_bytes zlen].
  repeat match goal with |- _ /\ _ => split end; try assumption.
  - (* the new map is apart from every reserved range (Hrf's reserved half) *)
    constructor; [|exact M3]. rewrite region_free_app in Hrf. apply andb_true_iff in Hrf as [Hrf _].
    exact (region_free_wsep _ _ _ Hrf).
  - constructor; [|exact M6]. unfold entry_ok. cbn [fst snd]. rewrite !unsigned_lit by lia. repeat split; lia.
  - constructor; [|exact M9]. rewrite region_free_app in Hrf. apply andb_true_iff in Hrf as [_ Hrf].
    apply (region_free_wsep (vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 nZ)). exact Hrf.
  - exact (proj1 MT).
  - exists L0. split; [|split; [exact HS| exact HB]].
    change ((Z_to_bv 64 z, Z_to_bv 64 nZ) :: vm_maps (m_vmmaps mo)) with (went (z, nZ) :: vm_maps (m_vmmaps mo)).
    cbn [map]. eapply Permutation_trans; [apply perm_skip; exact HP|]. apply Permutation_middle.
Qed.

Lemma AMI_commit : forall ch st st' mo E a n,
  AMI' ch st mo ->
  In E (vm_maps (m_vmmaps mo)) -> B E <= a -> a + n <= B E + S E -> a mod 4096 = 0 -> n mod 4096 = 0 -> 0 < n ->
  a_space_beg st' = a_space_beg st -> a_ptr_array st' = a_ptr_array st -> commit_bytes st + n <= commit_bytes st' ->
  AMI' ch st' (fixed_model mo F_FIXED a n).
Proof.
  intros ch st st' mo E a n H HinE HE1 HE2 Hal Hnl Hn Hsb Hpa Hcb.
  pose proof (AMI_ivs_wf _ _ _ H) as (Wm & Wn & Wl & Wsp).
  destruct H as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & MT & L0 & HP & HS & HB).
  pose proof MT as [[T1 T2] T3]. unfold ACEIL, ATOP_MAX in T1, T2.
  assert (HEok : bv_unsigned (fst E) + bv_unsigned (snd E) <= ATOP) by (destruct (proj1 (Forall_forall _ _) M6 E HinE) as (_ & _ & _ & ?); assumption).
  assert (Ha : 0 <= a /\ a + n < 2^64) by (unfold B, S in *; pose proof (bv_unsigned_in_range 64 (fst E)); lia).
  unfold fixed_model, with_mmap_replacement, with_mmap_backing. change (mmap_noreserve_b (Z_to_bv 64 F_FIXED)) with false. cbv iota.
  rewrite !unsigned_lit by lia.
  unfold AMI. model_proj. unfold mmap_fixed_rw_next. cbn [vm_reserved vm_maps vm_noaccess vm_limit vm_start_brk vm_brk vm_mmap_base vm_init_sp alloc_top].
  rewrite !unsigned_lit by lia. rewrite M1. cbn [List.filter].
  repeat match goal with |- _ /\ _ => split end; try assumption.
  all: try exact (proj1 MT).
  all: try (unfold alloc_top in *; cbn [vm_init_sp] in *; lia).
  - reflexivity.
  - apply maps_subtract_wf; [exact Wn| lia].
  - apply maps_subtract_wf; [exact Wl| lia].
  - exists L0. split; [exact HP|]. split. { unfold START in *. rewrite Hsb, Hpa. exact HS. }
    destruct (maps_subtract_sem _ a (a + n) Wn ltac:(lia)) as (_ & _ & Cn).
    destruct (maps_subtract_sem _ a (a + n) Wl ltac:(lia)) as (_ & _ & Cl).
    eapply Z.le_trans.
    { apply (sum_count_mono _ (fun x => Pm mo x || in_rng a (a + n) x)).
      intros x. unfold Pm. model_proj. cbn [vm_noaccess]. rewrite !covered_app, Cn, Cl.
      destruct (covered (vm_noaccess (m_vmmaps mo)) x), (covered (m_vm_lazy mo) x), (in_rng a (a + n) x); cbn; congruence. }
    eapply Z.le_trans; [apply sum_count_or_le|].
    fold (overlap_sum L0 a (a + n)).
    assert (HO : overlap_sum L0 a (a + n) <= n); [|lia].
    eapply Z.le_trans. { unfold overlap_sum. apply (sum_count_sub _ L0 (map went ch)). }
    fold (overlap_sum (L0 ++ map went ch) a (a + n)). unfold overlap_sum. rewrite <- (sum_count_perm _ _ _ HP).
    fold (overlap_sum (vm_maps (m_vmmaps mo)) a (a + n)).
    pose proof (overlap_sum_contained (vm_maps (m_vmmaps mo)) E a (a + n) M9 HinE HE1 HE2 ltac:(lia)). lia.
Qed.

Lemma seps_filter : forall f l, seps l -> seps (List.filter f l).
Proof.
  induction l as [|e l IH]; intros Hs; [constructor|]. apply seps_cons_inv in Hs as [Hf Hs]. cbn.
  destruct (f e); [|apply IH; exact Hs]. constructor; [|apply IH; exact Hs].
  apply (Forall_incl _ _ _ (incl_filter f l)) || (rewrite Forall_forall in *; intros q Hq; apply Hf; apply (incl_filter f l); exact Hq).
Qed.

End AMIT.
Arguments AMI_with_fds {RESV ATOP}.
Arguments AMI_atop {RESV ATOP}.
Arguments AMI_mono {RESV ATOP}.
Arguments AMI_ivs_wf {RESV ATOP}.
Arguments AMI_nonlazy_bound {RESV ATOP}.
Arguments AMI_grant {RESV ATOP}.
Arguments AMI_commit {RESV ATOP}.
End AsanInv.

Module AsanBudget.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import AsanCtrl_data.AsanCtrl.
Import MI_Inv_general.MI_Inv.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanCtrlProps OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
    RSimProgAnd5More.LB_Sum
  RSimProgAnd5More.SizeHist.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import BackingAlgebraAnd2More.BackingAlgebra.
Import AsanInv.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition mth (c : Z) : Z :=
  match c with
  | 3 => 11 | 4 => 15 | 6 => 23 | 7 => 31 | 8 => 39 | 9 => 47 | 10 => 55 | 11 => 63 | 12 => 71 | 13 => 79
  | 14 => 87 | 15 => 95 | 16 => 103 | 17 => 111 | 18 => 159 | 19 => 223 | 20 => 351 | 21 => 479 | 22 => 735
  | 23 => 991 | 24 => 1471 | 25 => 1983 | 26 => 3007 | 27 => 4031 | 28 => 6015 | 29 => 8063 | 30 => 12031
  | _ => 16128
  end.

Definition pred_of_class (c : Z) (z : Z) : bool :=
  if c =? 1 then z <=? 16 else if c =? 2 then (16 <? z) && (z <=? 48) else 4 * (mth c + 1) <=? z.

Definition class_chk (n : Z) : bool := pred_of_class (class_id (needed_size n)) n.
Definition cs_chk (n : Z) : bool :=
  let c := class_id (needed_size n) in pred_of_class c n && (size_of_class c <=? 2 * n + 32).
Lemma cs_chk_range : forallb cs_chk (zseq 0 (Z.to_nat 64513)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma class_chk_range : forallb class_chk (zseq 0 (Z.to_nat 64513)) = true.
Proof.
  apply forallb_forall. intros x Hx. pose proof (proj1 (forallb_forall _ _) cs_chk_range x Hx) as H.
  unfold cs_chk in H. cbv zeta in H. apply andb_true_iff in H. exact (proj1 H).
Qed.
Lemma class_chk_ok : forall n, 0 <= n <= 64512 -> pred_of_class (class_id (needed_size n)) n = true.
Proof. intros. apply (forallb_zseq class_chk 0 (Z.to_nat 64513) class_chk_range). rewrite Z2Nat.id; lia. Qed.

Definition budget_chk (c : Z) : bool := (size_of_class c * (HB / mth c + 4) <=? 2^28) && (6 <=? mth c) && (0 <=? size_of_class c).
Lemma budget_chk_range : forallb budget_chk (zseq 3 (Z.to_nat 29)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma budget_chk_ok : forall c, 3 <= c <= 31 -> size_of_class c * (HB / mth c + 4) <= 2^28 /\ 6 <= mth c /\ 0 <= size_of_class c.
Proof.
  intros c Hc. pose proof (forallb_zseq budget_chk 3 (Z.to_nat 29) budget_chk_range c ltac:(rewrite Z2Nat.id; lia)) as H.
  unfold budget_chk in H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. auto.
Qed.

Section Budget.
Variable ATOP : Z.

Definition sizes (L : list achunk) : list Z := map chunk_size L.

Lemma cntP_le_zcount : forall c L, 1 <= c -> Forall (chunk_wf ATOP) L ->
  cntP c L <= LB_Inv.zcount (pred_of_class c) (sizes L).
Proof.
  intros c L Hc HW. induction L as [|ch L IH]; [unfold cntP, LB_Inv.zcount, LB_Inv.zlen, AsanInv.zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. rewrite cntP_cons. unfold sizes. cbn [map]. rewrite
    RSimProgAnd5More.LB_Sum.zcount_cons. fold (sizes L).
  specialize (IH HW).
  destruct ch as [c' n|mb ms n]; cbn [is_prim_of chunk_size].
  - cbn in H1. destruct H1 as [Hn ->]. destruct (Z.eqb_spec (class_id (needed_size n)) c) as [E|NE].
    + subst c. rewrite (class_chk_ok n Hn). lia.
    + destruct (pred_of_class c n); lia.
  - destruct (pred_of_class c n); lia.
Qed.

Lemma zlen_secs_le : forall L, Forall (chunk_wf ATOP) L -> zlen (secs L) <= LB_Inv.zcount (fun z => 4 * (16127 + 1) <=? z) (sizes L).
Proof.
  intros L HW. induction L as [|ch L IH]; [unfold LB_Inv.zcount, LB_Inv.zlen, AsanInv.zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. rewrite secs_cons, zlen_app. unfold sizes. cbn [map]. rewrite
    RSimProgAnd5More.LB_Sum.zcount_cons. fold (sizes L).
  specialize (IH HW). destruct ch as [c' n|mb ms n]; cbn [sec_of chunk_size].
  - rewrite zlen_nil. destruct (_ <=? n); lia.
  - cbn in H1. destruct H1 as (Hn & _). replace (4 * (16127 + 1) <=? n) with true by (symmetry; apply Z.leb_le; lia). rewrite zlen_cons, zlen_nil. lia.
Qed.

Lemma secbytes_le : forall L, Forall (chunk_wf ATOP) L -> secbytes L <= zsum (List.filter (fun z => 64512 <? z) (sizes L)).
Proof.
  intros L HW. induction L as [|ch L IH]; [cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. specialize (IH HW). unfold sizes. cbn [map List.filter]. fold (sizes L).
  destruct ch as [c' n|mb ms n]; cbn [secbytes chunk_size].
  - cbn in H1. destruct H1 as (Hn & _). replace (64512 <? n) with false by (symmetry; apply Z.ltb_ge; lia). exact IH.
  - cbn in H1. destruct H1 as (Hn & _). replace (64512 <? n) with true by (symmetry; apply Z.ltb_lt; lia). rewrite zsum_cons. lia.
Qed.

Definition live_budget_list (L : list achunk) : Prop :=
  (forall c, 1 <= c <= 31 -> size_of_class c * cntP c L <= LMAX c) /\ zlen (secs L) <= SMAX /\ secbytes L <= LSBYTES.

Lemma live_budget_list_iff : forall st, live_budget st <-> live_budget_list (live_chunks st).
Proof. intros. unfold live_budget, live_budget_list. tauto. Qed.

Theorem live_budget_of_HISTOK : forall L, Forall (chunk_wf ATOP) L -> HISTOK (sizes L) -> live_budget_list L.
Proof.
  intros L HW HH.
  assert (HF : Forall (fun z => 0 <= z <= 2^30) (sizes L)).
  { unfold sizes. apply Forall_map. eapply Forall_impl; [|exact HW]. intros [c n|mb ms n] H; cbn in *; lia. }
  split; [|split].
  - intros c Hc. pose proof (cntP_le_zcount c L ltac:(lia) HW) as HC. unfold pred_of_class in HC.
    destruct (Z.eqb_spec c 1) as [->|N1].
    + pose proof (HISTOK_small _ HH). unfold LMAX. cbn. change (size_of_class 1) with 32. nia.
    + destruct (Z.eqb_spec c 2) as [->|N2].
      * pose proof (HISTOK_mid _ HH). unfold LMAX. cbn. change (size_of_class 2) with 64. nia.
      * destruct (budget_chk_ok c ltac:(lia)) as (B1 & B2 & B3).
        pose proof (HISTOK_large _ HH (mth c) B2).
        unfold LMAX. replace (c =? 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (c =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
        apply Z.le_trans with (size_of_class c * (HB / mth c + 4)); [apply Z.mul_le_mono_nonneg_l; lia| exact B1].
  - pose proof (zlen_secs_le L HW). pose proof (HISTOK_large _ HH 16127 ltac:(lia)). unfold SMAX. lia.
  - pose proof (secbytes_le L HW). pose proof (HISTOK_big_sum' _ HH HF). unfold LSBYTES. lia.
Qed.

Definition size2n_chk (n : Z) : bool := size_of_class (class_id (needed_size n)) <=? 2 * n + 32.
Lemma size2n_range : forallb size2n_chk (zseq 0 (Z.to_nat 64513)) = true.
Proof.
  apply forallb_forall. intros x Hx. pose proof (proj1 (forallb_forall _ _) cs_chk_range x Hx) as H.
  unfold cs_chk in H. cbv zeta in H. apply andb_true_iff in H. exact (proj2 H).
Qed.
Lemma size_le_2n : forall n, 0 <= n <= 64512 -> size_of_class (class_id (needed_size n)) <= 2 * n + 32.
Proof. intros. apply Z.leb_le. apply (forallb_zseq size2n_chk 0 (Z.to_nat 64513) size2n_range). rewrite Z2Nat.id; lia. Qed.

Lemma class_chunks_bound : forall c l, 1 <= c <= 31 -> Forall (chunk_wf ATOP) l -> Forall (fun ch => 0 <= chunk_size ch) l ->
  size_of_class c * cntP c l <= 2 * zsumc l + 32 * zlen l.
Proof.
  intros c l Hc HW HP. induction l as [|ch l IH]; [unfold cntP, zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. apply Forall_cons_iff in HP as [H2 HP]. specialize (IH HW HP).
  rewrite cntP_cons, zlen_cons. cbn [zsumc]. destruct ch as [c' n|mb ms n]; cbn [is_prim_of chunk_size] in *.
  - destruct H1 as [Hn ->]. destruct (Z.eqb_spec (class_id (needed_size n)) c) as [E|NE].
    + subst c. pose proof (size_le_2n n Hn). nia.
    + nia.
  - nia.
Qed.

Lemma zsumc_nonneg : forall l, Forall (fun ch => 0 <= chunk_size ch) l -> 0 <= zsumc l.
Proof. induction l; intros H; cbn; [lia|]. apply Forall_cons_iff in H as [H1 H]. specialize (IHl H). lia. Qed.

Lemma quarantine_class_bound : forall c bs, 1 <= c <= 31 -> Forall batch_wf bs -> Forall (chunk_wf ATOP) (qchunks bs) ->
  size_of_class c * cntP c (qchunks bs) <= 6 * bsum bs /\ 8192 * zlen bs <= bsum bs /\ 0 <= bsum bs.
Proof.
  intros c bs Hc HB HW. induction bs as [|b bs IH]; [unfold cntP, zlen; cbn; lia|].
  apply Forall_cons_iff in HB as [Hb HB]. rewrite qchunks_cons in HW. apply Forall_app in HW as [HWb HW].
  destruct (IH HB HW) as (I1 & I2 & I3). rewrite qchunks_cons, cntP_app, zlen_cons. cbn [bsum].
  destruct Hb as (B1 & B2 & B3 & B4).
  assert (HP : Forall (fun ch => 0 <= chunk_size ch) (b_chunks b)) by (eapply Forall_impl; [|exact B4]; cbv beta; intros ch Hch; lia).
  pose proof (class_chunks_bound c (b_chunks b) Hc HWb HP). pose proof (zsumc_nonneg _ HP).
  unfold Q_BATCH, Q_BATCH_BYTES in *. rewrite <- B1 in *. nia.
Qed.

Lemma room_of_AINV : forall pc pb st c,
  AINV ATOP pc pb st -> 1 <= c <= 31 -> size_of_class c <= 65536 -> 0 <= size_of_class c ->
  bsum (qbatches pb st) <= 2^28 + 2^22 -> size_of_class c * cntP c pc <= 2^20 ->
  size_of_class c * (cntP c (all_chunks pc pb st) + nbatch c (qbatches pb st) + 8) + 2^20 <= K_FREEARR_OFF.
Proof.
  intros pc pb st c HA Hc Hsz Hs0 HQ Hpc.
  destruct HA as (HC & HW & HBW & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLB).
  destruct HLB as (L1 & L2 & L3). specialize (L1 c Hc).
  unfold all_chunks in *. rewrite !cntP_app. apply Forall_app in HW as [HWpc HW]. apply Forall_app in HW as [HWl HWq].
  destruct (quarantine_class_bound c (qbatches pb st) Hc HBW HWq) as (Q1 & Q2 & Q3).
  assert (HN : size_of_class c * nbatch c (qbatches pb st) <= bsum (qbatches pb st)).
  { unfold nbatch. destruct (Z.eqb_spec c K_BATCH_CLASS) as [->|]; [|lia]. change (size_of_class K_BATCH_CLASS) with 8192. lia. }
  assert (HL : LMAX c <= 64 * (HB + 4)) by (unfold LMAX, HB; destruct (c =? 1); [lia|]; destruct (c =? 2); lia).
  unfold HB, K_FREEARR_OFF in *. nia.
Qed.

Lemma zsum2_app : forall l1 l2, zsum2 (l1 ++ l2) = zsum2 l1 + zsum2 l2.
Proof. induction l1; intros; cbn; [lia|]. rewrite IHl1. lia. Qed.

Lemma secs_bounds : forall L, Forall (chunk_wf ATOP) L ->
  64513 * zlen (secs L) <= secbytes L /\ zsum2 (secs L) <= secbytes L + 12296 * zlen (secs L) /\ 0 <= secbytes L.
Proof.
  intros L HW. induction L as [|ch L IH]; [unfold zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. destruct (IH HW) as (A & B & C).
  rewrite secs_cons, zlen_app, zsum2_app. destruct ch as [c n|mb ms n]; cbn [sec_of secbytes zsum2 snd] in *.
  - unfold zlen in *. cbn in *. lia.
  - destruct H1 as (Hn & -> & _). pose proof (sec_map_size_bounds n ltac:(lia)). unfold zlen in *. cbn [length app Z.of_nat] in *. lia.
Qed.

Lemma secbytes_le_zsumc : forall L, Forall (fun ch => 0 <= chunk_size ch) L -> secbytes L <= zsumc L.
Proof.
  induction L as [|ch L IH]; intros H; [cbn; lia|]. apply Forall_cons_iff in H as [H1 H]. specialize (IH H).
  destruct ch; cbn in *; lia.
Qed.

Lemma qchunks_secbytes : forall bs, Forall batch_wf bs -> secbytes (qchunks bs) <= bsum bs.
Proof.
  induction bs as [|b bs IH]; intros HB; [cbn; lia|]. apply Forall_cons_iff in HB as [Hb HB]. specialize (IH HB).
  rewrite qchunks_cons. cbn [bsum]. destruct Hb as (B1 & B2 & B3 & B4).
  assert (HP : Forall (fun ch => 0 <= chunk_size ch) (b_chunks b)) by (eapply Forall_impl; [|exact B4]; cbv beta; intros; lia).
  pose proof (secbytes_le_zsumc _ HP).
  assert (SA : forall l1 l2, secbytes (l1 ++ l2) = secbytes l1 + secbytes l2) by (induction l1 as [|[? ?|? ? ?] l1 IH1]; intros; cbn; rewrite ?IH1; lia).
  rewrite SA. unfold Q_BATCH_BYTES in *. lia.
Qed.

Lemma CH_bounds_gen : forall pc pb st QB,
  AINV ATOP pc pb st -> bsum (qbatches pb st) <= QB -> 0 <= QB <= 2^31 -> zlen (secs pc) <= 2 -> secbytes pc <= 2^31 ->
  64513 * zlen (CH pc pb st) <= 64513 * 1100 + QB /\ zsum2 (CH pc pb st) <= 2^33 + 2 * QB.
Proof.
  intros pc pb st QB HA HQ HQB Hpc1 Hpc2.
  destruct HA as (HC & HW & HBW & _ & _ & _ & _ & _ & _ & _ & _ & _ & (L1 & L2 & L3)).
  unfold CH, all_chunks in *. rewrite !secs_app, !zlen_app, !zsum2_app.
  apply Forall_app in HW as [HWpc HW]. apply Forall_app in HW as [HWl HWq].
  destruct (secs_bounds _ HWpc) as (P1 & P2 & P3). destruct (secs_bounds _ HWl) as (A1 & A2 & A3). destruct (secs_bounds _ HWq) as (Q1 & Q2 & Q3).
  pose proof (qchunks_secbytes _ HBW). unfold SMAX, LSBYTES, HB in *. nia.
Qed.

Lemma CH_bounds : forall pc pb st,
  AINV ATOP pc pb st -> bsum (qbatches pb st) <= 2^29 -> zlen (secs pc) <= 2 -> secbytes pc <= 2^31 ->
  zlen (CH pc pb st) <= 15000 /\ zsum2 (CH pc pb st) <= 2^34.
Proof.
  intros pc pb st HA HQ Hpc1 Hpc2. destruct (CH_bounds_gen pc pb st (2^29) HA HQ ltac:(lia) Hpc1 Hpc2) as [X Y]. split; [nia| lia].
Qed.

End Budget.

Arguments cntP_le_zcount {ATOP} c L.
Arguments zlen_secs_le {ATOP} L.
Arguments secbytes_le {ATOP} L.
Arguments live_budget_of_HISTOK {ATOP} L.
Arguments class_chunks_bound {ATOP} c l.
Arguments quarantine_class_bound {ATOP} c bs.
Arguments room_of_AINV {ATOP} pc pb st c.
Arguments secs_bounds {ATOP} L.
Arguments CH_bounds_gen {ATOP} pc pb st QB.
Arguments CH_bounds {ATOP} pc pb st.
End AsanBudget.

Module AsanTotalCore.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  RSimAnd8More.RSim AsanProgDepsAnd2More.AsanProgDeps.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Core.
Variable atop : Z.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable aok : aev -> Model -> Prop.
Variable apost : aev -> Model -> Z -> Model -> Prop.

Definition aev_node (e : aev) : option (node * (resp -> option Z)) :=
  match e with
  | AMmap a l p f => Some (NMmap a l p f, adec_mmap atop l p)
  | AMunmap a l => Some (NMunmap a l, adec_munmap a l)
  | AMprotect a l p => Some (NMprotect a l p, adec_mprotect a l)
  | ABrk req => Some (NBrk req, adec_raw)
  | ASetTid _ => Some (NSetTid, adec_raw)
  | AUndef _ => None
  end.

Lemma aev_tree_node : forall e,
  aev_tree atop e = match aev_node e with Some (n, d) => enode n d | None => Ret Unr end.
Proof. destruct e; reflexivity. Qed.

Definition node_sound : Prop :=
  forall e mo, aok e mo ->
    exists n d, aev_node e = Some (n, d)
    /\ (forall rsp mo' evs, step2 n mo rsp mo' evs -> evs = [] /\ exists z, d rsp = Some z /\ apost e mo z mo')
    /\ (exists rsp mo' evs, step2 n mo rsp mo' evs)
    /\ (forall code mo', ~ nexit n mo code mo').

Fixpoint atotal {R} (t : AM R) (mo : Model) (Post : R -> Model -> Prop) {struct t} : Prop :=
  match t with
  | SRet r => Post r mo
  | SVis e k => aok e mo /\ forall z mo', apost e mo z mo' -> atotal (k z) mo' Post
  end.

Lemma atotal_ret : forall {R} (r : R) mo Post, Post r mo -> atotal (SRet r) mo Post.
Proof. intros. exact H. Qed.

Lemma atotal_vis : forall {R} e (k : Z -> AM R) mo Post,
  aok e mo -> (forall z mo', apost e mo z mo' -> atotal (k z) mo' Post) -> atotal (SVis e k) mo Post.
Proof. intros. cbn. auto. Qed.

Lemma atotal_mono : forall {R} (t : AM R) mo (P Q : R -> Model -> Prop),
  (forall r mo', P r mo' -> Q r mo') -> atotal t mo P -> atotal t mo Q.
Proof.
  intros R t. induction t as [r|e k IH]; intros mo P Q HPQ H; cbn in *.
  - auto.
  - destruct H as [Hok Hk]. split; [exact Hok|]. intros z mo' Hp. eapply IH; [exact HPQ| exact (Hk _ _ Hp)].
Qed.


Hypothesis NS : node_sound.

Local Notation tpath2 := (tpath (node:=node) step2).
Local Notation texit2 := (texit (node:=node) step2 nexit).

Lemma atotal_paths : forall {R} (t : AM R) mo Post tr r mo',
  atotal t mo Post -> tpath2 (aembed atop t) mo tr r mo' ->
  tr = [] /\ exists a, r = Ok a /\ Post a mo'.
Proof.
  intros R t. induction t as [r0|e k IH]; intros mo Post tr r mo' Ht Hp; cbn in Ht.
  - rewrite aembed_ret in Hp. cbn in Hp. destruct Hp as (<- & <- & ->). split; [reflexivity|]. exists r0; auto.
  - destruct Ht as [Hok Hk]. destruct (NS e mo Hok) as (n & d & He & Hall & _ & _).
    rewrite aembed_vis, aev_tree_node, He in Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & z & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + exfalso. apply tpath_enode in Hp as (rsp & Hst & Hr).
      destruct (Hall _ _ _ Hst) as (_ & z & Hd & _). rewrite Hd in Hr. discriminate.
    + apply tpath_enode in Hp1 as (rsp & Hst & Hr).
      destruct (Hall _ _ _ Hst) as (-> & z' & Hd & Hpost). rewrite Hd in Hr. injection Hr as ->.
      cbn [app]. eapply IH; [exact (Hk _ _ Hpost)| exact Hp2].
Qed.

Lemma atotal_noexit : forall {R} (t : AM R) mo Post tr,
  atotal t mo Post -> ~ texit2 (aembed atop t) mo tr.
Proof.
  intros R t. induction t as [r0|e k IH]; intros mo Post tr Ht Hx; cbn in Ht.
  - rewrite aembed_ret in Hx. exact Hx.
  - destruct Ht as [Hok Hk]. destruct (NS e mo Hok) as (n & d & He & Hall & _ & Hne).
    rewrite aembed_vis, aev_tree_node, He in Hx. apply texit_ebind in Hx.
    destruct Hx as [Hx|(tr1 & z & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + apply texit_enode in Hx as (code & mo' & Hx & _). exact (Hne _ _ Hx).
    + apply tpath_enode in Hp1 as (rsp & Hst & Hr).
      destruct (Hall _ _ _ Hst) as (_ & z' & Hd & Hpost). rewrite Hd in Hr. injection Hr as ->.
      exact (IH _ _ _ _ (Hk _ _ Hpost) Hx2).
Qed.

Lemma atotal_some : forall {R} (t : AM R) mo Post,
  atotal t mo Post -> exists r mo', tpath2 (aembed atop t) mo [] r mo'.
Proof.
  intros R t. induction t as [r0|e k IH]; intros mo Post Ht; cbn in Ht.
  - exists (Ok r0), mo. rewrite aembed_ret. cbn. auto.
  - destruct Ht as [Hok Hk]. destruct (NS e mo Hok) as (n & d & He & Hall & (rsp & mo1 & evs & Hst) & _).
    destruct (Hall _ _ _ Hst) as (-> & z & Hd & Hpost).
    destruct (IH _ _ _ (Hk _ _ Hpost)) as (r & mo' & Hp).
    exists r, mo'. rewrite aembed_vis, aev_tree_node, He. apply tpath_ebind.
    destruct r as [|a].
    + exfalso. destruct (atotal_paths _ _ _ _ _ _ (Hk _ _ Hpost) Hp) as (_ & ? & E & _). discriminate.
    + right. exists [], z, mo1, []. split; [| split; [exact Hp| reflexivity]].
      apply tpath_enode. exists rsp. rewrite Hd. auto.
Qed.

Theorem atotal_STOT : forall {R} (t : AM R) (s : APS) mo (Post : R -> Model -> Prop),
  aps_atop s = atop ->
  atotal t mo Post ->
  STOT (St:=APS) step2 (fun R0 => texit (R:=R0) step2 nexit) (alift t s) mo (fun r s' mo' => s' = s /\ Post r mo').
Proof.
  intros R t s mo Post Hs Ht. unfold alift. rewrite Hs. split; [| split].
  - intros tr r mo' Hp. apply tpath_ebind in Hp. destruct Hp as [[Hp ->]|(tr1 & a & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + exfalso. destruct (atotal_paths _ _ _ _ _ _ Ht Hp) as (_ & ? & E & _). discriminate.
    + destruct (atotal_paths _ _ _ _ _ _ Ht Hp1) as (-> & a' & E & HP). injection E as <-.
      cbn in Hp2. destruct Hp2 as (<- & -> & ->). split; [reflexivity|]. exists a, s. auto.
  - intros tr Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & a & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + exact (atotal_noexit _ _ _ _ Ht Hx).
    + exact Hx2.
  - destruct (atotal_some _ _ _ Ht) as (r & mo' & Hp).
    destruct r as [|a].
    + exfalso. destruct (atotal_paths _ _ _ _ _ _ Ht Hp) as (_ & ? & E & _). discriminate.
    + exists (Ok (a, s)), mo'. apply tpath_ebind. right. exists [], a, mo', []. cbn. auto.
Qed.

End Core.
End AsanTotalCore.

Module AsanNodeSem.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import LinuxProcessSemantics.LinuxProcessSem.Checks.ExecutableSpecs.
Import MmapAndMprotect.Mmap MmapAndMprotect.Mprotect.
Import LinuxProcessSemantics.LinuxProcessSem.Run.
Import FOCore.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import NodesAAndSysStepF.NodesA.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanEmbed
  StdioAnd5More.Monad RSimAnd8More.RSim AsanProgDepsAnd2More.AsanProgDeps AsanTotalCore AsanInv.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* linux-process-semantics' own mmap placement and munmap, by full name *)
Module LMm := LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Module LPl := LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.

Lemma mmap_len_eq : forall len, 0 <= len < 2^63 -> page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) = mmap_len len.
Proof. intros. unfold mmap_len. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma mmap_len_bounds : forall l, 0 < l -> l <= mmap_len l < l + 4096.
Proof. intros. unfold mmap_len, page_round_up_Z, page_size. pose proof (Z.div_mod (l + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (l + 4096 - 1) 4096 ltac:(lia)). lia. Qed.

Section NodeSem.
Variable atop : Z.
Hypothesis Hatop : atop_ok atop.

Let atop_lt : atop < 2^47.
Proof. destruct Hatop as [_ H]. unfold ATOP_MAX in H. lia. Qed.

Let G_off : negb (mmap_off_aligned_b (Z_to_bv 64 0)) = false. Proof. reflexivity. Qed.
Let G_anon : forall flags, (flags = F_ANON \/ flags = F_FIXED \/ flags = F_FIXNORES) -> negb (mmap_anon_b (Z_to_bv 64 flags)) = false.
Proof. intros flags [-> |[-> | ->]]; reflexivity. Qed.

(* The mmap arm of the filtered node relation: its family is off, and its refusals are the errnos. *)
Lemma family_off_pure_mmap : forall l, injected_family_off alloc_forced_cfg (pure_input 222 l) = true.
Proof. intros l. reflexivity. Qed.

Lemma refusal_b_pure_mmap : forall l m r, refusal_b (pure_input 222 l) m r = errno_ret_in mmap_errnos r.
Proof. intros l m r. reflexivity. Qed.

Lemma asem_spurious_of_witness : forall i m eff eff0 m0 evs0,
  injected_family_off alloc_forced_cfg i = true ->
  refusal_b i m (eff_ret eff) = true ->
  syscall_spec i m (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff0 m0 evs0) -> refusal_b i m (eff_ret eff0) = false ->
  spurious_refusal_cfg alloc_forced_cfg i m eff.
Proof.
  intros i m eff eff0 m0 evs0 Hoff Hr Hs Hn.
  split; [exact Hoff | split; [exact Hr | exists eff0, m0, evs0; split; assumption]].
Qed.

(* the window the grant's gap lies in. At the anonymous grant is Linux's
   placement (LPl.linux_place_is behind place_declined_b); a NULL hint never declines (Lib/Nodes
   place_declined_b_null), and a gap in the bottom-up window [task_unmapped_base, alloc_top) is a placement
   (LPl.linux_place_exists, its right disjunct). The ASan model's gaps lie at or above Spec/RSimAnd8More.Gap's FLOOR,
   far above task_unmapped_base, so the producer meets it (AsanTotal.INV_grant_aok). *)
Definition grant_window (mo : Model) (nZ : Z) : Prop :=
  exists g, LMm.gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) LMm.task_unmapped_base
              (alloc_top (m_vmmaps mo)) nZ g.

(* The anonymous grant as a filtered step, and not an errno. *)
Lemma grant_step : forall len mo,
  0 < len <= 2^40 -> alloc_top (m_vmmaps mo) = atop ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  MmapAndMprotect.Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  grant_window mo (mmap_len len) ->
  exists a mo', nstepA (NMmap 0 len PROT_RW F_ANON) mo (mkEffectU a [] [(a, Z_to_bv 64 (mmap_len len))] [] [] []) mo' []
    /\ errno_ret_in mmap_errnos a = false.
Proof.
  intros len mo Hlen Htop Hbud Hgap Hwin.
  pose proof (mmap_len_bounds len ltac:(lia)) as ML.
  assert (HnPos : 0 < mmap_len len) by lia.
  assert (HnAl : mmap_len len mod page_size = 0) by (unfold mmap_len; apply LPl.page_round_up_Z_aligned).
  destruct (LPl.linux_place_exists (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) HnPos HnAl
              ltac:(destruct Hwin as [g Hg]; exists g; right; exact Hg)) as [p Hp].
  destruct (LPl.linux_place_admissible _ _ _ _ _ HnPos HnAl Hp) as (B1 & B2 & B3 & B4).
  pose proof atop_lt as AL.
  assert (Up : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  set (a := Z_to_bv 64 p).
  assert (A4 : LPl.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (Z_to_bv 64 0) (mmap_len len) a = true)
    by (apply LPl.linux_place_is_iff; [exact HnPos| exact HnAl| unfold a; rewrite Up; exact Hp]).
  assert (Ea : errno_ret_in mmap_errnos a = false).
  { apply errno_ret_in_below; [reflexivity|]. unfold a. rewrite Up. unfold two_pow_64. lia. }
  eexists a, _. split; [| exact Ea].
  apply nstepA_mmap_iff. split.
  2:{ apply spurious_refusal_not_refusal. rewrite refusal_b_pure_mmap. exact Ea. }
  unfold check_mmap.
  rewrite G_off, (G_anon F_ANON ltac:(auto)).
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_ANON) (Z_to_bv 64 0)) with true.
  cbv iota beta. rewrite mmap_len_eq by lia.
  rewrite (place_declined_b_null _ _ _). cbv iota beta zeta.
  rewrite Ea, A4.
  unfold mmap_noreserve_backed_ok. change (mmap_noreserve_b (Z_to_bv 64 F_ANON)) with false. cbv iota. rewrite (proj2 (Z.leb_le _ _) Hbud).
  cbn [andb]. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma grant_answers : forall len mo rsp mo' evs,
  0 < len <= 2^40 -> alloc_top (m_vmmaps mo) = atop ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  MmapAndMprotect.Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  grant_window mo (mmap_len len) ->
  nstepA (NMmap 0 len PROT_RW F_ANON) mo rsp mo' evs ->
  evs = [] /\ exists z, adec_mmap atop len PROT_RW rsp = Some z
   /\ z mod 4096 = 0 /\ 0 < z /\ z + mmap_len len <= atop
   /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 (mmap_len len)) = true
   /\ mo' = grant_model mo z (mmap_len len).
Proof.
  intros len mo rsp mo' evs Hlen Htop Hbud Hgap Hwin Hst.
  pose proof (mmap_len_bounds len ltac:(lia)) as ML.
  assert (HnPos : 0 < mmap_len len) by lia.
  assert (HnAl : mmap_len len mod page_size = 0) by (unfold mmap_len; apply LPl.page_round_up_Z_aligned).
  apply -> nstepA_mmap_iff in Hst. destruct Hst as [Hst Hns]. unfold check_mmap in Hst.
  rewrite G_off, (G_anon F_ANON ltac:(auto)) in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia).
  change (mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 F_ANON) (Z_to_bv 64 0)) with true in Hst.
  cbv iota beta in Hst. rewrite mmap_len_eq in Hst by lia.
  rewrite (place_declined_b_null _ _ _) in Hst. cbv iota beta zeta in Hst.
  assert (Er : errno_ret_in mmap_errnos (eff_ret rsp) = false).
  { destruct (errno_ret_in mmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso. apply Hns.
    destruct (grant_step len mo Hlen Htop Hbud Hgap Hwin) as (a0 & mo0 & Hs0 & Ea0).
    cbn [nstepA node_input] in Hs0. destruct Hs0 as (_ & Hs0 & _).
    apply (asem_spurious_of_witness _ _ _ _ _ _ (family_off_pure_mmap _) (eq_trans (refusal_b_pure_mmap _ _ _) Er) Hs0).
    rewrite refusal_b_pure_mmap. exact Ea0. }
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Er. cbn [eff_ret] in Hst. rewrite Er in Hst.
  destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
  destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
  cbv zeta in Hst.
  match type of Hst with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
  injection Hst as <- <-. split; [reflexivity|].
  apply andb_prop in E as [E Hzs]. apply andb_prop in E as [Hpl Hb].
  destruct (LPl.linux_place_is_admissible _ _ _ _ _ HnPos HnAl Hpl) as (Hal & Hpos & Htp & Hrf).
  apply listNN_eqb_eq in Hzs.
  rewrite Htop in Htp. unfold page_size in Hal.
  subst zs. exists (bv_unsigned r).
  assert (Hr : Z_to_bv 64 (bv_unsigned r) = r) by apply Z_to_bv_bv_unsigned.
  rewrite Hr. split.
  - unfold adec_mmap. change (PROT_RW =? 0) with false. cbv iota. unfold dec_mmap.
    rewrite !bv_eqb_refl.
    replace (mmap_addr_ok atop len [] (bv_unsigned r)) with true; [reflexivity|].
    symmetry. unfold mmap_addr_ok. cbn [avoids forallb]. unfold page_size. rewrite Hal, (proj2 (Z.ltb_lt _ _) Hpos), (proj2 (Z.leb_le _ _) Htp). reflexivity.
  - split; [exact Hal|]. split; [exact Hpos|]. split; [exact Htp|]. split; [exact Hrf|].
    unfold grant_model, with_mmap_backing. change (mmap_noreserve_b (Z_to_bv 64 F_ANON)) with false. cbv iota.
    rewrite Hr. reflexivity.
Qed.

Lemma grant_exists : forall len mo,
  0 < len <= 2^40 -> alloc_top (m_vmmaps mo) = atop ->
  vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo) ->
  MmapAndMprotect.Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true ->
  grant_window mo (mmap_len len) ->
  exists rsp mo' evs, nstepA (NMmap 0 len PROT_RW F_ANON) mo rsp mo' evs.
Proof.
  intros len mo Hlen Htop Hbud Hgap Hwin.
  destruct (grant_step len mo Hlen Htop Hbud Hgap Hwin) as (a & mo' & Hs & _). eauto.
Qed.

Lemma fixed_shape : forall flags, (flags = F_FIXED \/ flags = F_FIXNORES) ->
  mmap_modeled_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = false
  /\ mmap_fixed_rw_b (Z_to_bv 64 PROT_RW) (Z_to_bv 64 flags) (Z_to_bv 64 0) = true.
Proof. intros flags [-> | ->]; repeat split; reflexivity. Qed.

(* The fixed-in grant as a filtered step, and not an errno. *)
Lemma fixed_step : forall addr len flags mo,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len <= 2^40 -> 0 < addr -> addr mod 4096 = 0 ->
  alloc_top (m_vmmaps mo) = atop -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) n = true ->
  exists mo', nstepA (NMmap addr len PROT_RW flags) mo (mkEffectU (Z_to_bv 64 addr) [] [(Z_to_bv 64 addr, n)] [] [] []) mo' []
    /\ errno_ret_in mmap_errnos (Z_to_bv 64 addr) = false.
Proof.
  intros addr len flags mo Hfl Hlen Ha Hal Htop Hce n Hrf Hmc Hbud.
  assert (Ea : errno_ret_in mmap_errnos (Z_to_bv 64 addr) = false).
  { apply errno_ret_in_below; [reflexivity|]. pose proof atop_lt. pose proof (mmap_len_bounds len ltac:(lia)).
    rewrite (unsigned_lit addr) by lia. unfold two_pow_64. lia. }
  eexists _. split; [| exact Ea].
  apply nstepA_mmap_iff. split.
  2:{ apply spurious_refusal_not_refusal. rewrite refusal_b_pure_mmap. exact Ea. }
  unfold check_mmap.
  rewrite G_off, (G_anon flags ltac:(tauto)).
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (fixed_shape flags Hfl) as (S1 & S2 & S3 & S4). rewrite S1, S2, S3, S4. cbv iota beta.
  rewrite mmap_len_eq by lia. pose proof (mmap_len_bounds len ltac:(lia)) as ML. rewrite (unsigned_lit addr) by lia.
  cbv zeta.
  replace (two_pow_64 <=? addr + mmap_len len) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
  rewrite Htop, (proj2 (Z.leb_le _ _) Hce). unfold page_size. rewrite Hal. rewrite (proj2 (Z.ltb_lt _ _) Ha).
  cbn [negb Z.eqb]. fold n. rewrite Hrf, Hmc. cbn [andb].
  rewrite Ea. cbv iota. rewrite !bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl), Hbud. reflexivity.
Qed.

Lemma fixed_answers : forall addr len flags mo rsp mo' evs,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len <= 2^40 -> 0 < addr -> addr mod 4096 = 0 ->
  alloc_top (m_vmmaps mo) = atop -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) n = true ->
  nstepA (NMmap addr len PROT_RW flags) mo rsp mo' evs ->
  evs = [] /\ adec_mmap atop len PROT_RW rsp = Some addr
  /\ mo' = with_mmap_replacement (Z_to_bv 64 flags) (Z_to_bv 64 addr) n (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) (Z_to_bv 64 addr) n) mo).
Proof.
  intros addr len flags mo rsp mo' evs Hfl Hlen Ha Hal Htop Hce n Hrf Hmc Hbud Hst.
  apply -> nstepA_mmap_iff in Hst. destruct Hst as [Hst Hns]. unfold check_mmap in Hst.
  rewrite G_off, (G_anon flags ltac:(tauto)) in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia).
  destruct (fixed_shape flags Hfl) as (S1 & S2 & S3 & S4). rewrite S1, S2, S3, S4 in Hst. cbv iota beta in Hst.
  rewrite mmap_len_eq in Hst by lia. pose proof (mmap_len_bounds len ltac:(lia)) as ML. rewrite (unsigned_lit addr) in Hst by lia.
  cbv zeta in Hst.
  replace (two_pow_64 <=? addr + mmap_len len) with false in Hst by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
  rewrite Htop, (proj2 (Z.leb_le _ _) Hce) in Hst. unfold page_size in Hst. rewrite Hal in Hst. rewrite (proj2 (Z.ltb_lt _ _) Ha) in Hst.
  cbn [negb Z.eqb] in Hst. fold n in Hst. rewrite Hrf, Hmc in Hst. cbn [andb] in Hst.
  assert (Er : errno_ret_in mmap_errnos (eff_ret rsp) = false).
  { destruct (errno_ret_in mmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso. apply Hns.
    destruct (fixed_step addr len flags mo Hfl Hlen Ha Hal Htop Hce Hrf Hmc Hbud) as (mo0 & Hs0 & Ea0).
    cbn [nstepA node_input] in Hs0. destruct Hs0 as (_ & Hs0 & _).
    apply (asem_spurious_of_witness _ _ _ _ _ _ (family_off_pure_mmap _) (eq_trans (refusal_b_pure_mmap _ _ _) Er) Hs0).
    rewrite refusal_b_pure_mmap. exact Ea0. }
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Er. cbn [eff_ret] in Hst. rewrite Er in Hst.
  destruct ws; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct us; [|discriminate].
  match type of Hst with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
  injection Hst as <- <-. split; [reflexivity|].
  apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply bv_eqb_eq in E1. apply listNN_eqb_eq in E2. subst r zs.
  split; [|reflexivity].
  unfold adec_mmap. change (PROT_RW =? 0) with false. cbv iota. unfold dec_mmap. fold n. rewrite !bv_eqb_refl.
  rewrite unsigned_lit by lia.
  replace (mmap_addr_ok atop len [] addr) with true; [reflexivity|].
  symmetry. unfold mmap_addr_ok. cbn [avoids forallb]. unfold page_size. rewrite Hal, (proj2 (Z.ltb_lt _ _) Ha), (proj2 (Z.leb_le _ _) Hce). reflexivity.
Qed.

Lemma fixed_exists : forall addr len flags mo,
  (flags = F_FIXED \/ flags = F_FIXNORES) -> 0 < len <= 2^40 -> 0 < addr -> addr mod 4096 = 0 ->
  alloc_top (m_vmmaps mo) = atop -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) n = true ->
  exists rsp mo' evs, nstepA (NMmap addr len PROT_RW flags) mo rsp mo' evs.
Proof.
  intros addr len flags mo Hfl Hlen Ha Hal Htop Hce n Hrf Hmc Hbud.
  destruct (fixed_step addr len flags mo Hfl Hlen Ha Hal Htop Hce Hrf Hmc Hbud) as (mo' & Hs & _). eauto.
Qed.

(* linux-process-semantics' munmap. (1) Its check answers an errno (the ENOMEM arm) before the kept arm, and under
   alloc_forced_cfg that errno is a spurious refusal whenever the 0-return exact unmap is allowed, so the node's own
   refusal filter rules it out (as the mmap grant's). (2) Its kept arm rebuilds vm_maps with maps_subtract over the
   request (Sys/Mm/Mmap mmap_fixed_destroyed_next), where AsanInv.munmap_model names map_remove; the two agree on a
   separated ledger of nonempty entries (Lib/Decode.dec_maps_subtract_remove), which is exactly AsanInv.AMI's own seps
   and Forall (entry_ok ATOP) conjuncts: aok's AMunmap arm carries those two (linux-process-semantics' munmap asks for
   them; the anm_ lemmas below use them). *)
Lemma refusal_b_pure_munmap : forall l m r, refusal_b (pure_input 215 l) m r = errno_ret_in munmap_errnos r.
Proof. intros l m r. reflexivity. Qed.

Lemma family_off_pure_munmap : forall l, injected_family_off alloc_forced_cfg (pure_input 215 l) = true.
Proof. intros l. reflexivity. Qed.

Lemma munmap_errno_zero : errno_ret_in munmap_errnos (Z_to_bv 64 0) = false.
Proof. vm_compute. reflexivity. Qed.

(* The exact unmap as a filtered step, with return 0. *)
Lemma munmap_step0 : forall addr len mo,
  0 < len <= 2^40 -> 0 <= addr -> addr mod 4096 = 0 -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  exists mo', nstepA (NMunmap addr len) mo (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 addr, n)] [] []) mo' [].
Proof.
  intros addr len mo Hlen Ha Hal Hce n Hmh.
  pose proof (mmap_len_bounds len ltac:(lia)) as ML. pose proof TASK_SIZE_val as TS.
  eexists. cbn [nstepA]. apply nstep_munmap_iff. split.
  2:{ apply spurious_refusal_not_refusal. rewrite refusal_b_pure_munmap. exact munmap_errno_zero. }
  unfold check_munmap.
  rewrite (unsigned_lit addr) by lia. unfold page_size. rewrite Hal.
  rewrite w_is0_lit by lia. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb].
  rewrite mmap_len_eq by lia. cbv zeta.
  replace (TASK_SIZE <? addr + mmap_len len) with false by (symmetry; apply Z.ltb_ge; lia).
  fold n. rewrite Hmh. rewrite ?munmap_errno_zero. cbv iota beta.
  rewrite w_is0_lit by lia. cbn [Z.eqb]. rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma anm_seps_In2 : forall l x y, seps l -> In x l -> In y l -> x <> y -> wsep x y.
Proof.
  intros l x y Hs. induction Hs as [|p l HF Hs IH]; intros Hx Hy Hne; [destruct Hx|].
  rewrite Forall_forall in HF. destruct Hx as [<-|Hx], Hy as [<-|Hy].
  - congruence.
  - apply HF. exact Hy.
  - apply wsep_sym. apply HF. exact Hx.
  - apply IH; assumption.
Qed.

Lemma anm_maps_subtract_remove_seps : forall l (a n : word),
  seps l -> Forall (entry_ok atop) l -> map_has l a n = true ->
  maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n) = map_remove l a.
Proof.
  intros l a n Hs Hent Hmh.
  assert (Hin : In (a, n) l).
  { unfold map_has in Hmh. apply existsb_exists in Hmh as ([b0 s0] & Hin0 & He0).
    cbn [fst snd] in He0. apply andb_true_iff in He0 as [H1 H2].
    apply bv_eqb_eq in H1. apply bv_eqb_eq in H2. subst. exact Hin0. }
  assert (Hpos : forall p, In p l -> 0 < bv_unsigned (snd p)).
  { intros p Hp. destruct (proj1 (Forall_forall _ _) Hent p Hp) as (Hp1 & _ & _ & _). exact Hp1. }
  pose proof (Hpos (a, n) Hin) as Hnp. cbn [snd] in Hnp.
  apply (dec_maps_subtract_remove l a n Hnp).
  intros e He Hne. split; [| exact (Hpos e He)].
  pose proof (anm_seps_In2 l e (a, n) Hs He Hin Hne) as W.
  unfold wsep in W. cbn [fst snd] in W. exact W.
Qed.

Lemma munmap_answers : forall addr len mo rsp mo' evs,
  0 < len <= 2^40 -> 0 <= addr -> addr mod 4096 = 0 -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  seps (vm_maps (m_vmmaps mo)) ->
  Forall (entry_ok atop) (vm_maps (m_vmmaps mo)) ->
  nstepA (NMunmap addr len) mo rsp mo' evs ->
  evs = [] /\ adec_munmap addr len rsp = Some 0
  /\ mo' = munmap_model mo addr (mmap_len len).
Proof.
  intros addr len mo rsp mo' evs Hlen Ha Hal Hce n Hmh Hsep Hent Hst.
  destruct (munmap_step0 addr len mo Hlen Ha Hal Hce Hmh) as (mo0 & Hs0).
  pose proof (mmap_len_bounds len ltac:(lia)) as ML. pose proof TASK_SIZE_val as TS.
  cbn [nstepA] in Hst. apply -> nstep_munmap_iff in Hst. destruct Hst as [Hst Hns]. unfold check_munmap in Hst.
  rewrite (unsigned_lit addr) in Hst by lia. unfold page_size in Hst. rewrite Hal in Hst.
  rewrite w_is0_lit in Hst by lia. replace (len =? 0) with false in Hst by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb Z.eqb] in Hst.
  rewrite mmap_len_eq in Hst by lia. cbv zeta in Hst.
  replace (TASK_SIZE <? addr + mmap_len len) with false in Hst by (symmetry; apply Z.ltb_ge; lia).
  fold n in Hst. rewrite Hmh in Hst.
  assert (Er : errno_ret_in munmap_errnos (eff_ret rsp) = false).
  { destruct (errno_ret_in munmap_errnos (eff_ret rsp)) eqn:Er; [|reflexivity]. exfalso. apply Hns.
    cbn [nstepA nstep node_input] in Hs0. destruct Hs0 as (_ & Hs0 & _).
    apply (asem_spurious_of_witness _ _ _ _ _ _ (family_off_pure_munmap _) (eq_trans (refusal_b_pure_munmap _ _ _) Er) Hs0).
    rewrite refusal_b_pure_munmap. exact munmap_errno_zero. }
  destruct rsp as [r ws zs us cs ci]. cbn [eff_ret] in Er. rewrite Er in Hst. cbv iota beta in Hst.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  match type of Hst with (if ?c then _ else _) = _ => destruct c eqn:E; [|discriminate] end.
  injection Hst as <- <-. split; [reflexivity|].
  apply andb_prop in E as [E1 E2]. unfold w_is0 in E1. apply bv_eqb_eq in E1. apply listNN_eqb_eq in E2. subst r us.
  split.
  - unfold adec_munmap, dec_munmap. rewrite (unsigned_lit 0) by lia. cbn [Z.eqb]. fold n. rewrite !bv_eqb_refl. reflexivity.
  - unfold munmap_model, mmap_fixed_destroyed_next.
    rewrite (anm_maps_subtract_remove_seps (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n Hsep Hent Hmh).
    fold n. subst n. rewrite (unsigned_lit (mmap_len len)) by lia.
    rewrite (unsigned_lit addr) by lia. reflexivity.
Qed.

Lemma munmap_exists : forall addr len mo,
  0 < len <= 2^40 -> 0 <= addr -> addr mod 4096 = 0 -> addr + mmap_len len <= atop ->
  let n := Z_to_bv 64 (mmap_len len) in
  map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) n = true ->
  exists rsp mo' evs, nstepA (NMunmap addr len) mo rsp mo' evs.
Proof.
  intros addr len mo Hlen Ha Hal Hce n Hmh.
  destruct (munmap_step0 addr len mo Hlen Ha Hal Hce Hmh) as (mo' & Hs). eauto.
Qed.


Definition aok (e : aev) (mo : Model) : Prop :=
  match e with
  | AMmap addr len prot flags =>
      prot = PROT_RW /\ 0 < len <= 2^40 /\ alloc_top (m_vmmaps mo) = atop /\
      if addr =? 0 then
        flags = F_ANON /\ vm_backing_used mo + mmap_len len <= vm_limit (m_vmmaps mo)
        /\ MmapAndMprotect.Mmap.vm_gap_available (m_vmmaps mo) (mmap_len len) = true
        (* + the bottom-up window of linux-process-semantics' Linux placement *)
        /\ grant_window mo (mmap_len len)
      else
        (flags = F_FIXED \/ flags = F_FIXNORES) /\ 0 < addr /\ addr mod 4096 = 0 /\ addr + mmap_len len <= atop
        /\ region_free (vm_reserved (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
        /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
        /\ mmap_fixed_rw_budget_ok (Z_to_bv 64 flags) mo (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
  | AMunmap addr len =>
      0 < len <= 2^40 /\ 0 <= addr /\ addr mod 4096 = 0 /\ addr + mmap_len len <= atop
      /\ map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 addr) (Z_to_bv 64 (mmap_len len)) = true
      (* + AMI's own two conjuncts, for linux-process-semantics' maps_subtract rebuild *)
      /\ seps (vm_maps (m_vmmaps mo))
      /\ Forall (entry_ok atop) (vm_maps (m_vmmaps mo))
  | _ => False
  end.

Definition apost (e : aev) (mo : Model) (z : Z) (mo' : Model) : Prop :=
  match e with
  | AMmap addr len prot flags =>
      if addr =? 0 then
        z mod 4096 = 0 /\ 0 < z /\ z + mmap_len len <= atop
        /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) (Z_to_bv 64 z) (Z_to_bv 64 (mmap_len len)) = true
        /\ mo' = grant_model mo z (mmap_len len)
      else z = addr /\ mo' = fixed_model mo flags addr (mmap_len len)
  | AMunmap addr len => z = 0 /\ mo' = munmap_model mo addr (mmap_len len)
  | _ => False
  end.

Theorem asan_node_sound : node_sound atop nstepA aok apost.
Proof.
  intros e mo Hok. destruct e as [t|b|addr len prot flags|addr len|a l p|w]; try (destruct Hok; fail); try contradiction.
  -
    cbn [aok] in Hok. destruct Hok as (-> & Hlen & Htop & Hc).
    exists (NMmap addr len PROT_RW flags), (adec_mmap atop len PROT_RW). split; [reflexivity|].
    destruct (Z.eqb_spec addr 0) as [->|Hnz].
    + destruct Hc as (-> & Hbud & Hgap & Hwin). split; [|split].
      * intros rsp mo' evs Hst. destruct (grant_answers len mo rsp mo' evs Hlen Htop Hbud Hgap Hwin Hst) as (-> & z & Hd & H1 & H2 & H3 & H4 & ->).
        split; [reflexivity|]. exists z. split; [exact Hd|]. cbn [apost]. rewrite Z.eqb_refl. repeat split; auto.
      * apply grant_exists; auto.
      * intros code mo' Hx. exact Hx.
    + destruct Hc as (Hfl & Ha & Hal & Hce & Hrf & Hmc & Hbud). split; [|split].
      * intros rsp mo' evs Hst. destruct (fixed_answers addr len flags mo rsp mo' evs Hfl Hlen Ha Hal Htop Hce Hrf Hmc Hbud Hst) as (-> & Hd & ->).
        split; [reflexivity|]. exists addr. split; [exact Hd|]. cbn [apost]. replace (addr =? 0) with false by (symmetry; apply Z.eqb_neq; lia). split; reflexivity.
      * apply (fixed_exists addr len flags mo); auto.
      * intros code mo' Hx. exact Hx.
  -
    cbn [aok] in Hok. destruct Hok as (Hlen & Ha & Hal & Hce & Hmh & Hsep & Hent).
    exists (NMunmap addr len), (adec_munmap addr len). split; [reflexivity|]. split; [|split].
    + intros rsp mo' evs Hst. destruct (munmap_answers addr len mo rsp mo' evs Hlen Ha Hal Hce Hmh Hsep Hent Hst) as (-> & Hd & ->).
      split; [reflexivity|]. exists 0. split; [exact Hd|]. cbn [apost]. split; reflexivity.
    + apply (munmap_exists addr len mo); auto.
    + intros code mo' Hx. exact Hx.
Qed.

Corollary atotal_STOT_asan : forall {R} (t : AM R) (s : APS) mo (Post : R -> Model -> Prop),
  aps_atop s = atop ->
  atotal aok apost t mo Post ->
  STOT (St:=APS) nstepA (fun R0 => texit (R:=R0) nstepA nexit) (alift t s) mo (fun r s' mo' => s' = s /\ Post r mo').
Proof. intros. apply (atotal_STOT atop nstepA aok apost asan_node_sound); assumption. Qed.
End NodeSem.
End AsanNodeSem.
