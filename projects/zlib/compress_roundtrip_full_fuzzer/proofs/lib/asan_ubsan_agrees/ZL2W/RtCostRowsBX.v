(** * ZL2W.RtCostRowsBX — B's cost rows (          's map row 9) at the B AX instance (            ,           ;   
             s3, g-residue's yes: its ctabbx r2b plan as a NEW text, no REPLACE).  NEW.
    The B Section hypotheses the cost table leaves open in unit-d's RtM2WholeBX (      ) and        /        's
    RtM2MemBX / RtM2FileBX (         /       ), each proved at g-residue's values (          s1; M is the max of mcost
    over every window the live rep allows, reached at 2^23) over g-residue's RtCostTabBX r5 (CT_CALL = 2^31):
    - [HC2_BX] (WholeBX NW_HC2): compress2's AX cost RtC2JSB.ZC2J_COST = 738,197,601 <= CT_CALL (A's HC2_AX);
    - [ri_bBX] / [HRIB_BX] (RtCostTabBX's own Section premise HRIB): run_init's B budget at a plan, the body of
                  's RtRunInitKB.cost_riAX at [] pl 0 0 written out, <= 975,175,696 <= 2^30 at every decoded plan
      (A's HRIB_AX; its four helpers re-proved here at the B names, as A's copies sit in RtCostSitesAX, which reaches
      the A rt_sig).  NL_HRI (cost_riAX O pl R PL <= ri_bBX pl) is in ZL2W/RtCostRowsKBX, which reads RtRunInitKB;
    - [M_BX] and [HNW_BX] / [HNMX_BX] / [HPOT_BX] / [IP0_BX] (Mem / File HNW, HNMX, HPOT, IP0) at nmw = nmx = M;
    - [NPOT54_BX] / [NPOT52_BX] (Mem NPOT54 / File NPOT52): the run's owned blocks are dsownA's <= 5, isown's <= 2
      (the B texts' own ISOWN_LEN) and the two buffers, so at need 1 the rows hold with room to spare. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtCostTabBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2Run RtM0DRepB RtC2BXJK RtC2JSB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. compress2 (WholeBX NW_HC2): its AX cost is the constant ZC2J_COST *)
Lemma HC2_BX : forall {ptr : Type} (O1 O2 : list (ptr * Z)) (p : ptr) (bound L Src level : Z) (data : list Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2BXJK.c2_costAX O1 O2 p bound L Src level data <= CT_CALL.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2BXJK.c2_costAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2JSB.ZC2J_COST, CT_CALL. cbv. discriminate.
Qed.

(** ** 2. run_init's budget at a plan (A's ri_bAX, at B), and RtCostTabBX's HRIB *)
Lemma mcost_le_2p27_B : forall n, n <= 131072 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost n <= 2 ^ 27.
Proof. intros n H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost. destruct (Z.leb_spec n 64512); lia. Qed.

(** deflateInit2_'s B cost is at most five 2^27 blocks at any window 9..15 and memLevel 1..9 *)
Lemma dinit_le_B : forall wb ml, 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST wb ml <= 5 * 2 ^ 27 + 16.
Proof.
  intros wb ml HW HM. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.wsAR, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.hsAR,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.lbAR.
  rewrite !Z.shiftl_1_l.
  assert (W1 : 0 < 2 ^ wb <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  assert (H1 : 0 < 2 ^ (ml + 7) <= 2 ^ 16) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  assert (L1 : 0 < 2 ^ (ml + 6) <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia| apply Z.pow_le_mono_r; lia]).
  pose proof (mcost_le_2p27_B 5968 ltac:(lia)).
  pose proof (mcost_le_2p27_B (2 * 2 ^ wb) ltac:(lia)).
  pose proof (mcost_le_2p27_B (2 * 2 ^ (ml + 7)) ltac:(lia)).
  pose proof (mcost_le_2p27_B (4 * 2 ^ (ml + 6)) ltac:(lia)).
  lia.
Qed.

(** a decoded plan's settings: memLevel 1..9, deflate window bits (as deflateInit2_'s arm reads them) 9..15 *)
Lemma settings_bounds_B : forall c,
  1 <= s_mem (fst (settings_decode c)) <= 9
  /\ 9 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.arm_wbits (s_wbits (fst (settings_decode c))) <= 15.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c0]. destruct (rd8 c0) as [b1 c1]. destruct (rd8 c1) as [b2 c2].
  destruct (rd8 c2) as [b3 c3]. destruct (rd8 c3) as [b4 c4]. destruct (rd8 c4) as [b5 c5].
  cbn [fst s_mem s_wbits].
  pose proof (Z.mod_pos_bound b4 9 ltac:(lia)). pose proof (Z.mod_pos_bound b2 3 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 8 ltac:(lia)). pose proof (Z.mod_pos_bound b3 7 ltac:(lia)).
  split; [lia|].
  assert (F : b2 mod 3 = 0 \/ b2 mod 3 = 1 \/ b2 mod 3 = 2) by lia.
  unfold wbits_of, window_of.
  destruct F as [F|[F|F]]; rewrite F; cbv [Z.eqb Pos.eqb];
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.arm_wbits,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.arm_w;
    repeat (match goal with
            | |- context [if (?a <? ?b) then _ else _] => destruct (Z.ltb_spec a b)
            | |- context [if (?a =? ?b) then _ else _] => destruct (Z.eqb_spec a b)
            end; cbv beta iota); lia.
Qed.

Lemma pset_decode_B : forall d, p_set (fst (plan_decode d)) = fst (settings_decode d).
Proof.
  intros d. unfold plan_decode.
  destruct (settings_decode d) as [s c1]. destruct (rd8 c1) as [m c2]. destruct (rd8 c2) as [bd c3].
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]. destruct (rd8 c4) as [bi c5].
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. reflexivity.
Qed.

(** run_init's B budget: RtRunInitKB.cost_riAX [] pl 0 0 written out (cost_msAX is 0, deflateInit2_'s ZA_DINITAR_COST,
    inflateInit2_'s mcost 7176, the two pieces' mallocs).  RtCostRowsKBX.HRI_BX shows cost_riAX O pl R PL equals it. *)
Definition ri_bBX (pl : rt_plan) : Z :=
  0 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.P.ZAr_dinit_model.arm_wbits (s_wbits (p_set pl))) (s_mem (p_set pl))
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost 7176
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost RT_PIECE_MAX
  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost RT_PIECE_MAX.

(** RtCostTabBX's HRIB at the B instance: at a decoded plan run_init costs at most 975,175,696 <= 2^30 *)
Lemma HRIB_BX : forall d, ri_bBX (fst (plan_decode d)) <= 2 ^ 30.
Proof.
  intros d. unfold ri_bBX. rewrite pset_decode_B. destruct (settings_bounds_B d) as (BM & BW).
  pose proof (dinit_le_B _ _ BW BM) as DL.
  assert (E1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost 7176 = 134217728) by reflexivity.
  assert (E2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost RT_PIECE_MAX = 84934656) by reflexivity.
  rewrite E1, E2. lia.
Qed.

(** ** 3. The instance values (g-residue,           s1) and the credit rows at them *)
Definition M_BX : Z := 1150287872.

(** M is the mcost of the largest window the rep allows (2^23), and every mcost of a window of 2^w, w = 0 or 8..23 *)
Lemma M_BX_mcost23 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.mcost (2 ^ 23) = M_BX.
Proof. reflexivity. Qed.

Lemma HNW_BX : M_BX <= M_BX.
Proof. lia. Qed.

Lemma HNMX_BX : M_BX <= CT_CALL.
Proof. unfold M_BX, CT_CALL. lia. Qed.

Lemma HPOT_BX : forall {St ptr : Type} (z : rt_zc (@M St) ptr) (dpot : zDS z -> Z) (ipot : zIS z -> Z),
  (forall ds, dpot ds <= 0) -> (forall is, ipot is <= M_BX) ->
  forall r : mrun z, dpot (m_ds z r) + ipot (m_is z r) <= CT_CALL.
Proof. intros St ptr z dpot ipot HD HI r. pose proof (HD (m_ds z r)). pose proof (HI (m_is z r)). pose proof HNMX_BX. lia. Qed.

Lemma IP0_BX : forall {St ptr : Type} (z : rt_zc (@M St) ptr), forall is : zIS z, 0 <= (fun _ : zIS z => M_BX) is.
Proof. intros. unfold M_BX. lia. Qed.

(** ** 4. The need rows: the run's owned blocks (RtM2Run.rown_c = dsown ++ isown ++ the two pieces), at the B texts'
    zlib instance rzc_specA cu u2win (its Ceiling / AsanRes as MemBX / FileBX's Context) *)
Section Need.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.

Lemma dsownA_len_B : forall (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool)
  (ds : zDS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win)),
  (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr ds) <= 5)%nat.
Proof. intros cu u2win [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

Lemma rown_len_B : forall cu u2win
  (isown : zIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) ->
           list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)),
  (forall is, (length (isown is) <= 2)%nat) ->
  forall r : mrun (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win),
  (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2Run.rown_c (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) isown r) <= 9)%nat.
Proof.
  intros cu u2win isown HI r. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2Run.rown_c.
  rewrite !length_app. cbn [length].
  pose proof (dsownA_len_B cu u2win (m_ds _ r)). pose proof (HI (m_is _ r)). lia.
Qed.

(** MemBX NPOT54 at need_icw := 1 *)
Lemma NPOT54_BX : forall cu u2win
  (isown : zIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) ->
           list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)),
  (forall is, (length (isown is) <= 2)%nat) ->
  forall r : mrun (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win),
  Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2Run.rown_c (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) isown r)) + 1
  <= hneed_tab.
Proof. intros cu u2win isown HI r. pose proof (rown_len_B cu u2win isown HI r). unfold hneed_tab. lia. Qed.

(** FileBX NPOT52 (2 + rown + need_icf <= hneed_tab) at need_icf := 1; it holds for any need_icf <= 43 *)
Lemma NPOT52_BX : forall cu u2win
  (isown : zIS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) ->
           list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)),
  (forall is, (length (isown is) <= 2)%nat) ->
  forall r : mrun (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win),
  2 + Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2Run.rown_c (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) isown r)) + 1
  <= hneed_tab.
Proof. intros cu u2win isown HI r. pose proof (rown_len_B cu u2win isown HI r). unfold hneed_tab. lia. Qed.
End Need.
