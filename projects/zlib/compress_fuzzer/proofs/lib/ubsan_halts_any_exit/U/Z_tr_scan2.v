(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit Z_tr_fbpure Z_tr_scan1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel FillWinModel ScanModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_scan2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition scan_tree_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L + 212, dl_As L + 2904)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ DST m' L (scan_tree s t mc).




(* ---- helpers for scan_tree_spec (port 1.4 UBSan) ---- *)
Lemma zt2_dsA_sbf : forall m L s t p v b, dsA m L (set_bl_tree_fc (set_Len s t p v) b) <-> dsA m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dsB_sbf : forall m L s t p v b, dsB m L (set_bl_tree_fc (set_Len s t p v) b) <-> dsB m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dsC_sbf : forall m L s t p v b, dsC m L (set_bl_tree_fc (set_Len s t p v) b) <-> dsC m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dsD_sbf : forall m L s t p v b, dsD m L (set_bl_tree_fc (set_Len s t p v) b) <-> dsD m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dblc_sbf : forall m L s t p v b, dblc m L (set_bl_tree_fc (set_Len s t p v) b) <-> dblc m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dheap_sbf : forall m L s t p v b, dheap m L (set_bl_tree_fc (set_Len s t p v) b) <-> dheap m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_ddep_sbf : forall m L s t p v b, ddep m L (set_bl_tree_fc (set_Len s t p v) b) <-> ddep m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dwin_sbf : forall m L s t p v b, dwin m L (set_bl_tree_fc (set_Len s t p v) b) <-> dwin m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dprev_sbf : forall m L s t p v b, dprev m L (set_bl_tree_fc (set_Len s t p v) b) <-> dprev m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dhead_sbf : forall m L s t p v b, dhead m L (set_bl_tree_fc (set_Len s t p v) b) <-> dhead m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dpend_sbf : forall m L s t p v b, dpend m L (set_bl_tree_fc (set_Len s t p v) b) <-> dpend m L s.
Proof. intros. destruct s, t; split; intros H; exact H. Qed.
Lemma zt2_dlt_sbf : forall m L s t p v b, t <> TL -> dlt m L (set_bl_tree_fc (set_Len s t p v) b) <-> dlt m L s.
Proof. intros m L s t p v b HT. destruct s, t; try congruence; split; intros H; exact H. Qed.
Lemma zt2_ddt_sbf : forall m L s t p v b, t <> TD -> ddt m L (set_bl_tree_fc (set_Len s t p v) b) <-> ddt m L s.
Proof. intros m L s t p v b HT. destruct s, t; try congruence; split; intros H; exact H. Qed.
Lemma zt2_bl_dl : forall s t p v, t <> TB -> ds_bl_tree_dl (set_Len s t p v) = ds_bl_tree_dl s.
Proof. intros. destruct s, t; try congruence; reflexivity. Qed.
Lemma zt2_tree_len : forall s t, dlens s -> (t = TL \/ t = TD) -> arr_len (tree_dl s t) = tsize t.
Proof. intros s t H [-> | ->]; destruct H; cbn [tree_dl tsize]; assumption. Qed.
Lemma zt2_dlens_sbf : forall s t p v b, t <> TB -> dlens s -> arr_len b = 39 -> dlens (set_bl_tree_fc (set_Len s t p v) b).
Proof.
  intros s t p v b HT H LB. destruct H as [h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13].
  destruct s as [] eqn:Es; destruct t; try congruence.
  all: constructor; simpl;
  first [ assumption | (rewrite arr_len_set; assumption) | exact LB ].
Qed.
Lemma zt2_len_upd : forall s t p v i, 0 <= p < arr_len (tree_dl s t) ->
  Len (set_Len s t p v) t i = arr_get (arr_set (tree_dl s t) p (wrap16 v)) i.
Proof.
  intros s t p v i Hp. rewrite Len_set_Len by exact Hp. rewrite arr_get_set.
  assert (IB : arr_inb (tree_dl s t) p = true) by (apply arr_inb_spec; exact Hp).
  rewrite IB, andb_true_r. unfold Len. reflexivity.
Qed.
Lemma zt2_scan_eq : forall s t mc b',
  scan_tree_loop (Z.to_nat (mc + 1)) (set_bl_tree_fc (set_Len s t (mc + 1) 65535) (ds_bl_tree_fc s)) t mc 0 (-1) (arr_get (tree_dl s t) 0) 0
    (if arr_get (tree_dl s t) 0 =? 0 then 138 else 7) (if arr_get (tree_dl s t) 0 =? 0 then 3 else 4)
  = set_bl_tree_fc (set_Len s t (mc + 1) 65535) b' ->
  scan_tree s t mc = set_bl_tree_fc (set_Len s t (mc + 1) 65535) b'.
Proof.
  intros s t mc b' H.
  assert (E1 : set_bl_tree_fc (set_Len s t (mc + 1) 65535) (ds_bl_tree_fc s) = set_Len s t (mc + 1) 65535)
    by (destruct s, t; reflexivity).
  rewrite E1 in H.
  unfold scan_tree. unfold Len in *. cbv zeta.
  destruct (arr_get (tree_dl s t) 0 =? 0) eqn:Hz; cbn [andb]; first [rewrite Hz in H | idtac]; exact H.
Qed.

Ltac zt2_dj := cbn [disjoint_from toff tsize] in *; cbn [disjoint_from]; repeat match goal with |- _ /\ _ => split | |- True => exact I | _ => lia end.
Lemma zt2_ag : forall W m m' A n, munch W m m' -> wmono usegs m m' -> 0 <= A -> A + n < 4611686018427387904 -> disjoint_from W A n -> agree_on A (A + n) m m'.
Proof. intros W m0 m1 A n MU WM HA Hn D. assert (P64 : 2^64 = 18446744073709551616) by reflexivity. assert (Hn' : A + n <= 2^64) by (rewrite P64; lia). exact (agree_on_of_munch W m0 m1 A n MU WM HA Hn' D). Qed.
Lemma zt2_disj_in : forall lo sp Ts Te Bs Be X n, X + n <= lo -> (X + n <= Ts \/ Te <= X) -> (X + n <= Bs \/ Be <= X) ->
  disjoint_from [(lo, sp); (Ts, Te); (Bs, Be)] X n.
Proof. intros lo sp Ts Te Bs Be X n H0 H1 H2. cbn [disjoint_from]. split; [left; exact H0|]. split; [exact H1|]. split; [exact H2|exact I]. Qed.
Lemma zt2_scan_dst : forall (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z) (sp : word) (m m' : mem) (b' : arr),
  DST m L s -> (t = TL \/ t = TD) -> 0 <= mc -> mc + 1 < tsize t -> dlay_below L lo (bv_unsigned sp) ->
  munch [(lo, bv_unsigned sp); (dl_As L + toff t, dl_As L + toff t + 4 * tsize t); (dl_As L + 2748, dl_As L + 2904)] m m' ->
  wmono usegs m m' ->
  u8arr usegs m' (dl_As L + toff t) (u16s (avct (tree_fc s t) (arr_set (tree_dl s t) (mc + 1) (wrap16 65535)) (tsize t))) ->
  u8arr usegs m' (dl_As L + 2748) (u16s (avct b' (ds_bl_tree_dl s) 39)) -> arr_len b' = 39 ->
  DST m' L (set_bl_tree_fc (set_Len s t (mc + 1) 65535) b').
Proof.
  intros L s t mc lo sp m m' b' HD HT Hmc Hlt BEL MU WM AT AB LB.
  destruct HD as [A B C D LT DT BT BLC HEAP DEP WIN PREV HEAD PEND LENS LAY].
  pose proof LAY as LAYc.
  destruct LAY as [LS LW LP LH LBb LSS LSW LSP LSH LSB LWP LWH LWB LPH LPB LHB LSs LSw LSp LSh LSb].
  unfold blk_ok in LS, LW, LP, LH, LBb. destruct LS as (PS & _ & PS2 & _). destruct LW as (PW & _ & PW2 & _). destruct LP as (PP & _ & PP2 & _). destruct LH as (PH & _ & PH2 & _). destruct LBb as (PB & _ & PB2 & _).
  assert (P62 : 2^62 = 4611686018427387904) by reflexivity. rewrite P62 in PS2, PW2, PP2, PH2, PB2.
  clear LSS LWP LWH LWB LPH LPB LHB LSs LSw LSp LSh LSb.
  unfold apart in LSW, LSP, LSH, LSB.
  destruct BEL as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  assert (TOFF : 212 <= toff t /\ toff t + 4 * tsize t <= 2748 /\ 0 <= tsize t)
    by (destruct HT as [-> | ->]; cbn; lia).
  assert (TLN : arr_len (tree_dl s t) = tsize t) by (apply zt2_tree_len; [exact LENS | exact HT]).
  assert (ZL : 0 <= tsize t) by lia.

  constructor.
  - apply (proj2 (zt2_dsA_sbf m' L s t (mc + 1) 65535 b')). apply (dsA_agree m m' L s); [exact A|].
    apply (zt2_ag _ m m' (dl_As L) 212 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - apply (proj2 (zt2_dsB_sbf m' L s t (mc + 1) 65535 b')). apply (dsB_agree m m' L s); [exact B|].
    apply (zt2_ag _ m m' (dl_As L + 2904) 72 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - apply (proj2 (zt2_dsC_sbf m' L s t (mc + 1) 65535 b')). apply (dsC_agree m m' L s); [exact C|].
    apply (zt2_ag _ m m' (dl_As L + 5300) 8 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - apply (proj2 (zt2_dsD_sbf m' L s t (mc + 1) 65535 b')). apply (dsD_agree m m' L s); [exact D|].
    apply (zt2_ag _ m m' (dl_As L + 5881) 87 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - destruct HT as [-> | ->].
    + exact AT.
    + assert (TDO : toff TD = 2504) by reflexivity. assert (TDS : tsize TD = 61) by reflexivity.
      apply (proj2 (zt2_dlt_sbf m' L s TD (mc + 1) 65535 b' ltac:(discriminate))).
      apply (dlt_agree m m' L s); [exact LT|].
      apply (zt2_ag _ m m' (dl_As L + 212) 2292 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - destruct HT as [-> | ->].
    + assert (TLO : toff TL = 212) by reflexivity. assert (TLS : tsize TL = 573) by reflexivity.
      apply (proj2 (zt2_ddt_sbf m' L s TL (mc + 1) 65535 b' ltac:(discriminate))).
      apply (ddt_agree m m' L s); [exact DT|].
      apply (zt2_ag _ m m' (dl_As L + 2504) 244 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
    + exact AT.
  - cbn [dbt]. unfold dbt. cbn [ds_bl_tree_fc ds_bl_tree_dl set_bl_tree_fc].
    destruct HT as [-> | ->]; (rewrite (zt2_bl_dl s _ (mc + 1) 65535) by discriminate); exact AB.
  - apply (proj2 (zt2_dblc_sbf m' L s t (mc + 1) 65535 b')). apply (dblc_agree m m' L s); [exact BLC|].
    apply (zt2_ag _ m m' (dl_As L + 2976) 32 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - apply (proj2 (zt2_dheap_sbf m' L s t (mc + 1) 65535 b')). apply (dheap_agree m m' L s); [exact HEAP|].
    apply (zt2_ag _ m m' (dl_As L + 3008) 2292 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - apply (proj2 (zt2_ddep_sbf m' L s t (mc + 1) 65535 b')). apply (ddep_agree m m' L s); [exact DEP|].
    apply (zt2_ag _ m m' (dl_As L + 5308) 573 MU WM); [lia | lia | apply zt2_disj_in; [lia | first [left; lia | right; lia] | first [left; lia | right; lia]]].
  - apply (proj2 (zt2_dwin_sbf m' L s t (mc + 1) 65535 b')). apply (dwin_agree m m' L s); [exact WIN|].
    apply (zt2_ag _ m m' (dl_Aw L) 65536 MU WM); [lia | lia | apply zt2_disj_in; [lia | destruct LSW as [H | H]; [right; lia | left; lia] | destruct LSW as [H | H]; [right; lia | left; lia]]].
  - apply (proj2 (zt2_dprev_sbf m' L s t (mc + 1) 65535 b')). apply (dprev_agree m m' L s); [exact PREV|].
    apply (zt2_ag _ m m' (dl_Ap L) 65536 MU WM); [lia | lia | apply zt2_disj_in; [lia | destruct LSP as [H | H]; [right; lia | left; lia] | destruct LSP as [H | H]; [right; lia | left; lia]]].
  - apply (proj2 (zt2_dhead_sbf m' L s t (mc + 1) 65535 b')). apply (dhead_agree m m' L s); [exact HEAD|].
    apply (zt2_ag _ m m' (dl_Ah L) 65536 MU WM); [lia | lia | apply zt2_disj_in; [lia | destruct LSH as [H | H]; [right; lia | left; lia] | destruct LSH as [H | H]; [right; lia | left; lia]]].
  - apply (proj2 (zt2_dpend_sbf m' L s t (mc + 1) 65535 b')). apply (dpend_agree m m' L s); [exact PEND|].
    apply (zt2_ag _ m m' (dl_Ab L) 65536 MU WM); [lia | lia | apply zt2_disj_in; [lia | destruct LSB as [H | H]; [right; lia | left; lia] | destruct LSB as [H | H]; [right; lia | left; lia]]].
  - apply (zt2_dlens_sbf s t (mc + 1) 65535 b' ltac:(destruct HT as [-> | ->]; discriminate) LENS LB).
  - exact LAYc.
Qed.

Lemma scan_tree_spec : forall (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST m L s -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_SC_STACK -> dlay_below L lo (bv_unsigned sp) ->
  (t = TL \/ t = TD) -> 0 <= mc -> mc + 1 < tsize t ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl s t) i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get (tree_dl s t) i <= 15) ->
  a0 = wz (dl_As L) -> a1 = wz (dl_As L + toff t) -> a2 = wz mc ->
  evt usegs (scan_tree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s t mc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_SCAN_TREE) fc None m (seg_rom usegs)).
Proof.
  intros L s t mc lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m HD MI STK LO BEL HT Rmc RNT HB1 HB2 Ha0 Ha1 Ha2.
  assert (LAY : dlay_ok L) by exact (st_lay _ _ _ _ HD).
  assert (LN : dlens s) by exact (st_lens _ _ _ _ HD).
  assert (TLN : arr_len (tree_dl s t) = tsize t) by (apply zt2_tree_len; [exact LN | exact HT]).
  assert (TOFF : 212 <= toff t /\ toff t + 4 * tsize t <= 2748 /\ 0 <= tsize t)
    by (destruct HT as [-> | ->]; cbn; lia).
  assert (TM : (dl_As L + toff t) mod 4 = 0).
  { destruct (lo_s L LAY) as (_ & AL & _ & _). destruct HT as [-> | ->]; cbn; lia. }
  assert (ARRT : u8arr usegs m (dl_As L + toff t) (u16s (avct (tree_fc s t) (tree_dl s t) (tsize t)))).
  { destruct HT as [-> | ->]; [exact (st_lt _ _ _ _ HD) | exact (st_dt _ _ _ _ HD)]. }
  assert (ARRB : u8arr usegs m (dl_As L + 2748) (u16s (avct (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39)))
    by exact (st_bt _ _ _ _ HD).
  assert (LNB : arr_len (ds_bl_tree_fc s) = 39) by exact (ln_btf _ LN).
  assert (HL : forall i, Len (set_Len s t (mc + 1) 65535) t i = arr_get (arr_set (tree_dl s t) (mc + 1) (wrap16 65535)) i).
  { intros i. apply zt2_len_upd. lia. }
  pose proof (scan_tree_body L (dl_As L + toff t) (tsize t) mc (tree_fc s t) (tree_dl s t) (ds_bl_tree_dl s)
    (set_Len s t (mc + 1) 65535) t (ds_bl_tree_fc s) lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ARRT TLN ARRB LNB MI LAY STK LO BEL TM
    ltac:(lia) ltac:(lia) Rmc RNT HL HB1 HB2 Ha0 Ha1 Ha2) as BODY.
  eapply evt_cut.
  - exact BODY.
  - intros ms' PO. unfold scan_tree_body_post in PO.
    destruct PO as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & b' & m' & E & MUc & WMc & MIc & STKc & ARRT2 & ARRB2 & LNB2 & LOOP).
    subst ms'.
    apply evt_done. unfold scan_tree_post.
    do 16 eexists.
    split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MUc]; intros x Hx; cbn [outside] in *; destruct Hx as [A1 [A2 _]]; split; [exact A1 | split; [intro H; apply A2; lia | split; [intro H; apply A2; lia | exact I]]]|].
    split; [exact WMc|].
    split; [exact MIc|].
    split; [exact STKc|].
    rewrite (zt2_scan_eq s t mc b' LOOP).
    exact (zt2_scan_dst L s t mc lo sp m m' b' HD HT Rmc ltac:(lia) BEL MUc WMc ARRT2 ARRB2 LNB2).
Qed.
