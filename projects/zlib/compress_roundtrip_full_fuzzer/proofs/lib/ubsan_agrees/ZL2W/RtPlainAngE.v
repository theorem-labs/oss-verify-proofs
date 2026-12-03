(** * ZL2W.RtPlainAngE (unit-d,           ;           s1). NEW.
    The angelic plain law's EVW, event by event: from       's per-event ledger premise and the placement invariant,
    the path through Prog.ev_step built on RtPlainAngW's grant witnesses.
    Here: path helpers, and the paths of brk(0), a brk grow, a fresh mmap (read-write or inaccessible), the
    guard page, munmap and mprotect. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Prog Malloc KInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtPairSim RtPairA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW expanded *)

(** ** 1. Paths through the Spec monad's combinators *)

Section TP.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.

Lemma tp_ret : forall {A} (a : A) (s : St) mo, tpath step (mret a s) mo [] (Ok (a, s)) mo.
Proof. intros. cbn. auto. Qed.

Lemma tp_upd : forall (f : St -> St) s mo, tpath step (mupd f s) mo [] (Ok (tt, f s)) mo.
Proof. intros. cbn. auto. Qed.

Lemma tp_get : forall (s : St) mo, tpath step (mget s) mo [] (Ok (s, s)) mo.
Proof. intros. cbn. auto. Qed.

Lemma tp_mbind : forall {A C} (m : M St A) (f : A -> M St C) s mo a s1 mo1 r mo2,
  tpath step (m s) mo [] (Ok (a, s1)) mo1 -> tpath step (f a s1) mo1 [] (Ok r) mo2 ->
  tpath step (mbind m f s) mo [] (Ok r) mo2.
Proof.
  intros A C m f s mo a s1 mo1 r mo2 H1 H2. unfold mbind. apply tpath_ebind. right.
  exists [], (a, s1), mo1, []. split; [exact H1|]. split; [exact H2| reflexivity].
Qed.

Lemma tp_msys : forall {A} n (dec : resp -> option A) (s : St) mo rsp mo' a,
  step n mo rsp mo' [] -> dec rsp = Some a -> tpath step (msys n dec s) mo [] (Ok (a, s)) mo'.
Proof.
  intros A n dec s mo rsp mo' a Hs Hd. unfold msys, enode. cbn [tpath].
  exists rsp, mo', [], []. split; [exact Hs|]. rewrite Hd. cbn. auto.
Qed.
End TP.

(** a granted memory step is an nstep plus its grant *)
Lemma nstep_ok_mem : forall n mo rsp mo' evs, mem_node n -> nstep n mo rsp mo' evs -> mem_granted n rsp ->
  nstep_ok n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs Hm Hs Hg. split; [destruct n; try contradiction; exact Hs| exact Hg]. Qed.

(** ** 2. brk(0) *)

Section E.
Context {CE__ : Ceiling}.

Lemma ev_brk0_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo,
  step (NBrk 0) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_eff mo) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo) [] ->
  tpath step (Prog.ev_step (Malloc.EBrk 0) s0) mo []
        (Ok (bv_unsigned (vm_brk (m_vmmaps mo)), Prog.set_brk_ps (bv_unsigned (vm_brk (m_vmmaps mo))) s0))
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo).
Proof.
  intros step s0 mo Hs. cbn [Prog.ev_step]. replace (0 =? 0) with true by reflexivity.
  eapply tp_mbind.
  - apply (tp_msys step (NBrk 0) dec_brk0 s0 mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_eff mo) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo)); [exact Hs|].
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_eff_shape. reflexivity.
  - eapply tp_mbind; [apply tp_upd| apply tp_ret].
Qed.

Lemma ev_brk0 : forall s0 mo,
  tpath nstep (Prog.ev_step (Malloc.EBrk 0) s0) mo []
        (Ok (bv_unsigned (vm_brk (m_vmmaps mo)), Prog.set_brk_ps (bv_unsigned (vm_brk (m_vmmaps mo))) s0))
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo)
  /\ tpath nstep_ok (Prog.ev_step (Malloc.EBrk 0) s0) mo []
        (Ok (bv_unsigned (vm_brk (m_vmmaps mo)), Prog.set_brk_ps (bv_unsigned (vm_brk (m_vmmaps mo))) s0))
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_mo mo).
Proof.
  intros s0 mo. split.
  - apply ev_brk0_path. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_nstep.
  - apply ev_brk0_path. apply nstep_ok_mem; [exact I| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brk0_nstep| left; reflexivity].
Qed.

(** ** 3. a brk grow *)

Lemma pru_mono : forall x y, x <= y -> page_round_up_Z x <= page_round_up_Z y.
Proof.
  intros x y H. unfold page_round_up_Z, page_size. apply Z.mul_le_mono_nonneg_r; [lia|].
  apply Z.div_le_mono; lia.
Qed.

Lemma pru_ge : forall x, x <= page_round_up_Z x.
Proof.
  intros x. unfold page_round_up_Z, page_size.
  pose proof (Z.mod_pos_bound (x + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.div_mod (x + 4096 - 1) 4096 ltac:(lia)).
  lia.
Qed.

Lemma pru_le : forall x, page_round_up_Z x <= x + 4095.
Proof.
  intros x. unfold page_round_up_Z, page_size. pose proof (Z.mul_div_le (x + 4096 - 1) 4096 ltac:(lia)). lia.
Qed.

(** the program accepts the granted grow as BrkGrown *)
Lemma dec_brkg : forall mo cur req, 0 < cur < req -> req <= alloc_ceiling -> req < 2 ^ 64 ->
  bv_unsigned (vm_brk (m_vmmaps mo)) = cur ->
  dec_brk cur req (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff mo (Z_to_bv 64 req)) = Some BrkGrown.
Proof.
  intros mo cur req Hc Hr Hr64 Hb.
  assert (Er : bv_unsigned (Z_to_bv 64 req) = req) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small; lia).
  assert (Eu : brk_unmaps (Z_to_bv 64 req) (vm_brk (m_vmmaps mo)) = []).
  { unfold brk_unmaps, brk_page_range. rewrite Er, Hb. pose proof (pru_mono cur req ltac:(lia)).
    replace (page_round_up_Z req <? page_round_up_Z cur) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (0 <? cur); reflexivity. }
  assert (Eg : brk_is_grow (Z_to_bv 64 req) (Z_to_bv 64 req) (vm_brk (m_vmmaps mo)) = true).
  { unfold brk_is_grow. rewrite (w_is0_pos (Z_to_bv 64 req)) by lia. rewrite Er, Hb.
    replace (0 <? cur) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (cur <? req) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff, dec_brk. rewrite Eu. cbn [eff_ret].
  unfold brk_zeros. rewrite Eg. rewrite Er, Hb.
  replace (req =? cur) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
  rewrite Z.eqb_refl. replace (req <=? alloc_ceiling) with true by (symmetry; apply Z.leb_le; exact Hr). cbn [andb].
  unfold brk_new_pages, zeros_of, brk_page_range, Mem.wa.
  destruct (page_round_up_Z cur <? page_round_up_Z req); [| reflexivity].
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma ev_brkg_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo req, req <> 0 ->
  step (NBrk req) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff mo (Z_to_bv 64 req)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_mo mo (Z_to_bv 64 req)) [] ->
  dec_brk (Prog.ps_brk s0) req (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_eff mo (Z_to_bv 64 req)) = Some BrkGrown ->
  tpath step (Prog.ev_step (Malloc.EBrk req) s0) mo [] (Ok (req, Prog.set_brk_ps req s0))
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.brkg_mo mo (Z_to_bv 64 req)).
Proof.
  intros step s0 mo req Hz Hs Hd. cbn [Prog.ev_step].
  replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hz).
  eapply tp_mbind; [apply tp_get|].
  eapply tp_mbind; [apply (tp_msys step (NBrk req) _ s0 mo _ _ BrkGrown Hs Hd)|].
  eapply tp_mbind; [apply tp_upd| apply tp_ret].
Qed.

(** brk_grow_ok from a free window above the break, the ceiling and the budget *)
Lemma brk_grow_ok_of : forall mo req b, bv_unsigned (vm_brk (m_vmmaps mo)) = b ->
  0 < b < req -> page_round_up_Z req + 4096 <= alloc_top (m_vmmaps mo) -> alloc_top (m_vmmaps mo) < 2 ^ 62 ->
  (forall a sz, In (a, sz) (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) ->
     bv_unsigned a + bv_unsigned sz <= b \/ page_round_up_Z req + 4096 <= bv_unsigned a) ->
  vm_backing_used mo + (page_round_up_Z req - page_round_up_Z b) <= vm_limit (m_vmmaps mo) ->
  brk_grow_ok mo (Z_to_bv 64 req) (Z_to_bv 64 req) = true.
Proof.
  intros mo req b Hbe Hb Htop Htop2 Hfree Hbud.
  pose proof (pru_ge b) as G1. pose proof (pru_le b) as G2. pose proof (pru_mono b req ltac:(lia)) as G3.
  pose proof (pru_ge req) as G4.
  assert (Er : bv_unsigned (Z_to_bv 64 req) = req) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small; lia).
  unfold brk_grow_ok. rewrite Hbe, Er.
  replace (0 <? b) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (b <? req) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  apply andb_true_iff. split.
  - destruct (page_round_up_Z b <? page_round_up_Z req) eqn:Elt; [| reflexivity]. apply Z.ltb_lt in Elt.
    apply andb_true_iff. split; [apply Z.leb_le; lia|].
    apply region_free_intro. intros a sz Hin. unfold iv_overlap. unfold page_size.
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small by lia.
    destruct (Hfree a sz Hin) as [Hl|Hr].
    + apply andb_false_iff. left. apply Z.ltb_ge. lia.
    + apply andb_false_iff. right. apply Z.ltb_ge. lia.
  - (*            (7706): the brk charge is page-rounded (Mmap.brk_grow_bytes) *)
    unfold brk_budget_ok, brk_grow_bytes. cbv zeta. apply Z.leb_le. rewrite Er, Hbe. lia.
Qed.

(** ** 4. fresh maps, the guard, munmap, mprotect: the program's decoders accept the witnesses' answers *)

Lemma mmap_addr_ok_of : forall len g, g mod page_size = 0 -> 0 < g -> g + mmap_len len <= alloc_ceiling ->
  mmap_addr_ok len [] g = true.
Proof.
  intros len g H1 H2 H3. unfold mmap_addr_ok, avoids. cbn [forallb].
  rewrite (proj2 (Z.eqb_eq _ _) H1), (proj2 (Z.ltb_lt _ _) H2), (proj2 (Z.leb_le _ _) H3). reflexivity.
Qed.

Lemma ev_mmap_rw_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo len g mo',
  step (NMmap 0 len Malloc.PROT_RW KInv.MAPF) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_eff g (mmap_len len)) mo' [] ->
  g mod page_size = 0 -> 0 < g < 2 ^ 63 -> g + mmap_len len <= alloc_ceiling ->
  tpath step (Prog.ev_step (Malloc.EMmap 0 len Malloc.PROT_RW KInv.MAPF) s0) mo [] (Ok (g, s0)) mo'.
Proof.
  intros step s0 mo len g mo' Hs Hal Hg Hc.
  assert (Eg : bv_unsigned (Z_to_bv 64 g) = g) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small; lia).
  cbn [Prog.ev_step].
  replace (negb (Z.land KInv.MAPF Prog.MAP_FIXED_Z =? 0)) with false by (vm_compute; reflexivity).
  replace (Malloc.PROT_RW =? 0) with false by (vm_compute; reflexivity).
  eapply tp_mbind; [apply (tp_msys step _ _ s0 mo _ _ (MmOk g) Hs)| apply tp_ret].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapf_eff, dec_mmap. rewrite (proj2 (bv_eqb_eq _ _) eq_refl), (proj2 (bv_eqb_eq _ _) eq_refl).
  rewrite Eg, (mmap_addr_ok_of len g Hal ltac:(lia) Hc). reflexivity.
Qed.

Lemma ev_mmap_none_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo len g mo',
  step (NMmap 0 len Malloc.PROT_NONE KInv.MAPF) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapn_eff g (mmap_len len)) mo' [] ->
  g mod page_size = 0 -> 0 < g < 2 ^ 63 -> g + mmap_len len <= alloc_ceiling ->
  tpath step (Prog.ev_step (Malloc.EMmap 0 len Malloc.PROT_NONE KInv.MAPF) s0) mo [] (Ok (g, s0)) mo'.
Proof.
  intros step s0 mo len g mo' Hs Hal Hg Hc.
  assert (Eg : bv_unsigned (Z_to_bv 64 g) = g) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.u64_small; lia).
  cbn [Prog.ev_step].
  replace (negb (Z.land KInv.MAPF Prog.MAP_FIXED_Z =? 0)) with false by (vm_compute; reflexivity).
  replace (Malloc.PROT_NONE =? 0) with true by (vm_compute; reflexivity).
  eapply tp_mbind; [apply (tp_msys step _ _ s0 mo _ _ (MmOk g) Hs)| apply tp_ret].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mmapn_eff, dec_mmap_none. rewrite (proj2 (bv_eqb_eq _ _) eq_refl), (proj2 (bv_eqb_eq _ _) eq_refl).
  rewrite Eg, (mmap_addr_ok_of len g Hal ltac:(lia) Hc). reflexivity.
Qed.

Lemma ev_guard_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo A mo',
  step (NMmap A Malloc.PGSZ Malloc.PROT_NONE KInv.MAPFX) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_eff A) mo' [] -> 0 < A < 2 ^ 62 ->
  tpath step (Prog.ev_step (Malloc.EMmap A Malloc.PGSZ Malloc.PROT_NONE KInv.MAPFX) s0) mo [] (Ok (A, s0)) mo'.
Proof.
  intros step s0 mo A mo' Hs HA.
  cbn [Prog.ev_step].
  replace (negb (Z.land KInv.MAPFX Prog.MAP_FIXED_Z =? 0)) with true by (vm_compute; reflexivity).
  eapply tp_mbind; [apply (tp_msys step _ _ s0 mo _ _ Prog.FxDone Hs)| apply tp_ret].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.fixg_eff, Prog.dec_mmap_fixed. rewrite (proj2 (bv_eqb_eq _ _) eq_refl).
  replace (bv_eqb (Z_to_bv 64 4096) (Z_to_bv 64 (mmap_len Malloc.PGSZ))) with true by (vm_compute; reflexivity).
  rewrite (errno_of_lit A) by lia. try rewrite (proj2 (bv_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma ev_munmap_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo a len mo',
  step (NMunmap a len) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_eff a (mmap_len len)) mo' [] ->
  tpath step (Prog.ev_step (Malloc.EMunmap a len) s0) mo [] (Ok (0, s0)) mo'.
Proof.
  intros step s0 mo a len mo' Hs. cbn [Prog.ev_step].
  eapply tp_mbind; [apply (tp_msys step _ _ s0 mo _ _ (RgDone true) Hs)| apply tp_ret].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.munm_eff, dec_munmap. replace (bv_unsigned (Z_to_bv 64 0) =? 0) with true by (vm_compute; reflexivity).
  rewrite (proj2 (bv_eqb_eq _ _) eq_refl), (proj2 (bv_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma ev_mprotect_path : forall (step : node -> Model -> resp -> Model -> list event -> Prop) s0 mo A mo',
  step (NMprotect A Malloc.PGSZ Malloc.PROT_RW) mo (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mprw_eff A) mo' [] ->
  tpath step (Prog.ev_step (Malloc.EMprotect A Malloc.PGSZ Malloc.PROT_RW) s0) mo [] (Ok (0, s0)) mo'.
Proof.
  intros step s0 mo A mo' Hs. cbn [Prog.ev_step].
  eapply tp_mbind; [apply (tp_msys step _ _ s0 mo _ _ (RgDone true) Hs)| apply tp_ret].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngW.mprw_eff, Prog.dec_mprotect_rw, dec_mprotect.
  replace (bv_unsigned (Z_to_bv 64 0) =? 0) with true by (vm_compute; reflexivity).
  rewrite (proj2 (bv_eqb_eq _ _) eq_refl).
  replace (bv_eqb (Z_to_bv 64 4096) (Z_to_bv 64 (mmap_len Malloc.PGSZ))) with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

End E.
