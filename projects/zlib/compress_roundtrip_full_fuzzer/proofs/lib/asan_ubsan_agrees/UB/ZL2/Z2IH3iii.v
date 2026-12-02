(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2IH3iii — IH3 context (iii) at the slow machine (pc-inflate,           ;       ).

    Context (iii): the session has fed the first n bytes of the frame (a flush point of n bytes for the first t
    bytes of X), read them all, and written fewer than t bytes. Then 512 more no-input calls give a byte.

    Why. Run the session through the starving-anchor S2 chain (ZL2/Z2SvInst.S2_finalS_cb2) over F = the first n
    bytes and x = the first t bytes of X: at every boundary with fewer than t bytes written, the big twin from the
    current state (all of F's rest, here nothing) runs to an end RMin-related to the one call on F, so it writes
    t - B bytes ([CBS_not_stall]). A twin from a stall with no input leaves at once and writes nothing
    (Z2StallB.dispatch_restall), so the state is not a stall, so B = t, against B < t. Hence a non-moving
    Z_NO_FLUSH / Z_SYNC_FLUSH call is impossible, and a non-moving Z_BLOCK / Z_TREES call lowers bphi (       's
    form C), which is below 512 (       's (d0)); both are the named hypotheses of ZL2/Z2IH3iiS, as for (ii). *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2i.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fExitF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fEnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2k.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3ii.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3iiS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2SvSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2SvInst.
Import ListNotations.
Local Open Scope Z_scope.

(** The anchor premise: the one call on F, at every room from |x| below 2^31, consumes F, writes x and answers
    Z_OK or Z_BUF_ERROR. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition zsdecS {ptr : Type} (i : istate ptr) (F x : list Z) : Prop :=
  forall Rz, zlength x <= Rz < 2 ^ 64 -> forall a : ptr * list Z, exists i1 msg rc,
    zs_step i F Rz (Some a) = (i1, zlength F, x, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).

(** ** The twin cannot start on a stall while x is not all written *)

Lemma CBS_not_stall : forall {ptr : Type} F x zf Rz D WB SI (i : istate ptr) B,
  CBS F x zf Rz D WB SI i [] (zlength F) B -> ir_put (w_r zf) = zlength x -> B < zlength x -> B <= Rz ->
  Z2IH3ii.STALL (ii_x i) -> False.
Proof.
  intros ptr F x zf Rz D WB SI i B C HP HBx HBR (Hscn & Hb0 & Hl0).
  unfold CBS in C. destruct C as (_ & _ & _ & _ & _ & HA & HB & _ & n & ym & yf & SN & Ed & R).
  set (ys := call_start (ii_x i) (zcb F Rz (zlength F) B (ii_z i))) in SN.
  destruct (Z2IH3ii.call_start_regs (ii_x i) (zcb F Rz (zlength F) B (ii_z i))) as (Rh & Rho & Rbi & Rle & Rs).
  fold ys in Rh, Rho, Rbi, Rle, Rs.
  assert (Hin : zlength (zc_input (zcb F Rz (zlength F) B (ii_z i))) = 0).
  { unfold zcb. cbn [zc_input]. rewrite skipn_all2; [reflexivity|].
    unfold zlength. rewrite Nat2Z.id. lia. }
  assert (Hav : zc_avail_out (zcb F Rz (zlength F) B (ii_z i)) = Rz - B) by reflexivity.
  assert (Sy : SCN (w_s ys) (ir_hold (w_r ys)) (ir_bits (w_r ys))).
  { rewrite Rs, Rho, Rbi. destruct (is_mode (ii_x i) =? TYPE) eqn:T; [| exact Hscn].
    apply Z.eqb_eq in T. exact (Z2IH3ii.SCN_typedo _ _ _ T Hscn). }
  assert (Ly : 0 <= is_length (w_s ys)) by (rewrite Rs; destruct (is_mode (ii_x i) =? TYPE); exact Hl0).
  destruct (dispatch_restall ivar_slow NF ys ltac:(rewrite Rh, Hin; reflexivity) ltac:(rewrite Rbi; exact Hb0)
              ltac:(rewrite Rle, Hav; lia) Ly Sy) as (w'' & Ed'' & NP & _).
  assert (Py : ir_put (w_r ys) = 0) by (unfold ys; apply cs_put).
  inversion SN as [w0 E0 E1 | n1 w0 u0 v0 Ed0 _ E0 E1 E2]; subst.
  - rewrite Ed in Ed''. injection Ed'' as <-.
    destruct NP as (_ & _ & _ & Np & _).
    pose proof (rm_put _ _ _ _ R) as Rp. lia.
  - rewrite Ed0 in Ed''. discriminate Ed''.
Qed.

(** ** (iii) at one call of the slow machine *)

Section Iii.
Context {ptr : Type}.

Theorem iii_slow_step : forall F x zf Rz D WB (i : istate ptr) B ao pw jw fl i1 used outb rc m,
  0 < WB ->
  CALLRELS F x zf Rz D WB (SIzF WB) -> zlength F + 4 < rt_bud -> zlength x <= Rz < 2 ^ 64 ->
  ir_put (w_r zf) = zlength x ->
  CBS F x zf Rz D WB (SIzF WB) i [] (zlength F) B -> B < zlength x ->
  Z1fS2k.AOk x Rz ao -> fl <> Z_FINISH -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  zstep ivar_slow i [] ao (Some (pw, jw)) fl = (i1, used, outb, rc, m) ->
  outb <> [].
Proof.
  intros F x zf Rz D WB i B ao pw jw fl i1 used outb rc m HWB HCR HF4 HRz HP C HBx Hao Hfl HB HT E.
  assert (Hnx : next_ofF F (zlength F) [] []).
  { unfold next_ofF. cbn [app]. split; [apply zlength_nonneg|]. split; [unfold zlength; cbn [length Z.of_nat]; lia | reflexivity]. }
  pose proof (STEPS F x zf Rz D WB (SIzF WB) (SIzF_chk WB) HF4 HRz HCR i [] (zlength F) B [] ao pw jw fl
                Hfl C Hnx Hao) as ST.
  cbn [app] in ST. rewrite E in ST.
  intros Hout. subst outb.
  destruct ST as (Hu & _ & _ & Hrc & [Hfull | C1]).
  { exfalso. unfold zlength in Hfull at 1. cbn [length Z.of_nat] in Hfull. lia. }
  assert (Hu0 : used = 0) by (unfold zlength in Hu; cbn [length Z.of_nat] in Hu; lia). subst used.
  pose proof C as C0. unfold CBS in C0. destruct C0 as (HSI & Hzs & _ & _ & _ & _ & HBr & _).
  destruct HSI as (HU & _ & _ & Hwb).
  destruct Hao as (Hao0 & Haox).
  assert (Hok : izc_ok [] ao = true) by (apply Z1fS2k.izc_ok_of; [unfold zlength; cbn [length Z.of_nat]; lia | lia]).
  destruct (I4bS2k.zstep_eff i [] ao pw jw fl Hok) as (ans & s1 & zr & asked & w' & EZ & EP & _).
  rewrite EZ in E. injection E as Ei Eu Eo Erc _.
  assert (HZ : zcall_ok (izc i [] ao)) by (apply zcall_ok_mk; [exact (Forall_nil _) | unfold zlength; cbn [map length Z.of_nat]; lia | lia | exact Hzs]).
  assert (HW : WCL (ii_x i)) by (unfold WCL; intros X; exfalso; lia).
  assert (Hrc' : zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) by (rewrite Erc; exact Hrc).
  pose proof (Z2IH3ii.inflate_p_stall ivar_slow ans (ii_x i) (izc i [] ao) fl s1 zr asked HU HZ HW EP Hrc' HB HT
                eq_refl Eo ltac:(cbn [izc zc_avail_out]; lia)) as STL.
  cbn [skipn] in C1. rewrite Z.add_0_r in C1. cbn [zlength length Z.of_nat] in C1.
  rewrite Z.add_0_r in C1.
  apply (CBS_not_stall F x zf Rz D WB (SIzF WB) i1 B C1 HP HBx ltac:(lia)). rewrite <- Ei. exact STL.
Qed.

End Iii.

(** ** The count of non-moving calls at the end of F *)

Section SeqS.
Context {ptr : Type}.
Variables (F x : list Z) (zf : iw) (Rz D WB : Z).
Hypothesis HWB : 0 < WB.
Hypothesis HCR : CALLRELS F x zf Rz D WB (SIzF WB).
Hypothesis HF4 : zlength F + 4 < rt_bud.
Hypothesis HRz : zlength x <= Rz < 2 ^ 64.
Hypothesis HP : ir_put (w_r zf) = zlength x.
Hypothesis HC : Z2IH3iiS.BT_STOP_DECR_S.
Hypothesis HR : Z2IH3iiS.BT_RANGE.

Definition OKOPS (o : @ziopF ptr) : Prop :=
  Z1fS2k.AOk x Rz (zf_ao o) /\ zf_extra o = [] /\ zf_alloc o <> None /\ zf_fl o <> Z_FINISH /\ zf_ao o < 2 ^ 32.

Lemma seq_boundS : forall (more : list (@ziopF ptr)) (j : istate ptr) B j' u' c2 o2,
  CBS F x zf Rz D WB (SIzF WB) j [] (zlength F) B -> B < zlength x ->
  Forall OKOPS more ->
  zrun ivar_slow j [] more = (j', u', c2, o2) -> o2 = [] ->
  Z.of_nat (length more) <= Z2IH3iiS.bphi (ii_x j).
Proof.
  induction more as [|o more IH]; intros j B j' u' c2 o2 C HBx Hops Er Ho.
  - pose proof C as C0. unfold CBS in C0. destruct C0 as ((HU & _) & _).
    pose proof (HR _ HU). cbn [length Z.of_nat]. lia.
  - pose proof C as C0. unfold CBS in C0. destruct C0 as ((HU & _ & _ & Hwb) & Hzs & _ & _ & _ & _ & HBr & _).
    pose proof (Forall_inv Hops) as (Hao & Hext & Hal & Hfl & Hao32). pose proof (Forall_inv_tail Hops) as Hops'.
    destruct (zf_alloc o) as [[pw jw]|] eqn:EA; [| exfalso; apply Hal; reflexivity].
    cbn [zrun] in Er. rewrite EA, Hext in Er. cbn [app] in Er.
    destruct (zstep ivar_slow j [] (zf_ao o) (Some (pw, jw)) (zf_fl o)) as [[[[j1 used] outb] rc] m] eqn:E.
    destruct (zrun ivar_slow j1 (skipn (Z.to_nat used) []) more) as [[[j2 u2] c3] o3] eqn:E2.
    injection Er as Ej Eu Ec Eo. subst c2 o2.
    apply app_eq_nil in Ho as [Hob Ho3]. subst outb.
    assert (Hnx : next_ofF F (zlength F) [] []).
    { unfold next_ofF. cbn [app]. split; [apply zlength_nonneg|]. split; [unfold zlength; cbn [length Z.of_nat]; lia | reflexivity]. }
    pose proof (STEPS F x zf Rz D WB (SIzF WB) (SIzF_chk WB) HF4 HRz HCR j [] (zlength F) B [] (zf_ao o) pw jw
                  (zf_fl o) Hfl C Hnx Hao) as ST.
    cbn [app] in ST. rewrite E in ST.
    destruct ST as (Hu & _ & _ & Hrc & [Hfull | C1]).
    { exfalso. unfold zlength in Hfull at 1. cbn [length Z.of_nat] in Hfull. lia. }
    assert (Hu0 : used = 0) by (unfold zlength in Hu; cbn [length Z.of_nat] in Hu; lia). subst used.
    cbn [skipn] in C1. rewrite Z.add_0_r in C1. unfold zlength in C1 at 2. cbn [length Z.of_nat] in C1.
    rewrite Z.add_0_r in C1.
    destruct (Z.eq_dec (zf_fl o) Z_BLOCK) as [FB | FB]; [| destruct (Z.eq_dec (zf_fl o) Z_TREES) as [FT | FT]].
    3:{ exfalso. exact (iii_slow_step F x zf Rz D WB j B (zf_ao o) pw jw (zf_fl o) j1 0 [] rc m HWB HCR HF4
                          HRz HP C HBx Hao Hfl FB FT E eq_refl). }
    all: assert (FBT : zf_fl o = Z_BLOCK \/ zf_fl o = Z_TREES) by (first [left; exact FB | right; exact FT]).
    all: destruct Hao as (Hao0 & Haox).
    all: assert (Hok : izc_ok [] (zf_ao o) = true)
           by (apply Z1fS2k.izc_ok_of; [unfold zlength; cbn [length Z.of_nat]; lia | lia]).
    all: destruct (I4bS2k.zstep_eff j [] (zf_ao o) pw jw (zf_fl o) Hok) as (ans & s1 & zr & asked & w' & EZ & EP & _).
    all: rewrite EZ in E; injection E as Ei Eu2 Eo2 Erc _.
    all: assert (HZ : zcall_ok (izc j [] (zf_ao o)))
           by (apply zcall_ok_mk; [exact (Forall_nil _) | unfold zlength; cbn [map length Z.of_nat]; lia | lia | exact Hzs]).
    all: assert (HW : WCL (ii_x j)) by (unfold WCL; intros X; exfalso; lia).
    all: assert (Hck : inflateStateCheck (ii_x j) = false) by exact (proj1 (SIzF_chk WB _ (proj1 C))).
    all: assert (Hrc' : zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) by (rewrite Erc; exact Hrc).
    all: assert (NS : ~ SCN s1 (is_hold s1) (is_bits s1)).
    all: try (intros X;
              assert (C1' : CBS F x zf Rz D WB (SIzF WB) j1 [] (zlength F) B) by exact C1;
              pose proof C1' as C2; unfold CBS in C2; destruct C2 as ((HU1 & _) & _);
              rewrite <- Ei in HU1; cbn [ii_x] in HU1;
              destruct (Z2IH3iiS.UI_ranges s1 HU1) as (Hb1 & Hl1);
              apply (CBS_not_stall F x zf Rz D WB (SIzF WB) j1 B C1' HP HBx ltac:(lia));
              rewrite <- Ei; cbn [ii_x]; split; [exact X | split; [exact Hb1 | exact Hl1]]).
    all: destruct (HC ivar_slow ans (ii_x j) (izc j [] (zf_ao o)) (zf_fl o) s1 zr asked eq_refl HU HZ HW Hck FBT EP
                     Hrc' Eu2 ltac:(rewrite Eo2; reflexivity) ltac:(cbn [izc zc_avail_out]; lia) ltac:(cbn [izc zc_input map]; unfold zlength; cbn [length Z.of_nat]; lia)
                     ltac:(cbn [izc zc_avail_out]; lia) NS) as (_ & Hdec).
    all: pose proof (IH j1 B j2 u2 c3 o3 C1 HBx Hops' E2 Ho3) as IH1.
    all: rewrite <- Ei in IH1; cbn [ii_x] in IH1.
    all: cbn [length]; rewrite Nat2Z.inj_succ; lia.
Qed.

End SeqS.

(** ** At the slow machine, sessions without Z_FINISH *)

Theorem iii_slow_seq : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  Z2IH3iiS.BT_STOP_DECR_S -> Z2IH3iiS.BT_RANGE ->
  forall (ptr : Type) (i : istate ptr) (F x : list Z) (ops more : list (@ziopF ptr)) (i' : istate ptr)
    (codes outs : list Z) i'' u'' codes2 outs2,
    HStartF WB i -> zsdecS i F x -> BaseD D i F x -> zlength x < 2 ^ 64 -> zlength F + 4 < rt_bud ->
    zfed ops = F -> Forall (fun o => zf_extra o = []) more ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
    Forall (fun o => zf_fl o <> Z_FINISH) (ops ++ more) ->
    zrun ivar_slow i [] ops = (i', [], codes, outs) -> zlength outs < zlength x ->
    zrun ivar_slow i' [] more = (i'', u'', codes2, outs2) -> (512 <= length more)%nat ->
    Forall (fun o => zf_ao o < 2 ^ 32) more ->
    outs2 <> [].
Proof.
  intros D WB HWB HDW T L HC HR ptr i F x ops more i' codes outs i'' u'' codes2 outs2 HS Hdec HB0 Hx31 HF4 Hall
    Hext Hao Hbnd Hal Hfl Erun Hlt Em Hlen Hm32.
  assert (Hfed : exists rest, zfed (ops ++ more) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app. fold (zfed more).
    rewrite (Z2IH3iiS.zfed_nil_extra more Hext), !app_nil_r. exact Hall. }
  destruct (S2_finalS_cb2 D WB HWB HDW T L ptr i F x (ops ++ more) HS Hdec HB0 Hx31 HF4 Hfed Hao Hbnd Hal Hfl)
    as (zf & Rz & HCR & HRz & HP & HAOk & Hpre).
  destruct (Hpre ops more i' [] codes outs eq_refl Erun Hlt) as (A' & C & HA).
  assert (HA' : A' = zlength F).
  { rewrite Hall in HA. unfold zlength in HA at 1. cbn [length Z.of_nat] in HA. lia. }
  subst A'.
  intros Ho2. subst outs2.
  assert (Hops : Forall (OKOPS x Rz) more).
  { apply Forall_app in HAOk as [_ HA2]. apply Forall_app in Hal as [_ Hal2]. apply Forall_app in Hfl as [_ Hfl2].
    clear - rtbud_ge__ HA2 Hal2 Hfl2 Hext Hm32. induction more as [|o more IH]; [constructor|].
    inversion HA2; inversion Hal2; inversion Hfl2; inversion Hext; inversion Hm32; subst.
    constructor; [unfold OKOPS; split; [assumption | split; [assumption | split; [assumption | split; assumption]]] | apply IH; assumption]. }
  pose proof (seq_boundS F x zf Rz D WB (proj1 HWB) HCR HF4 HRz HP HC HR more i' (zlength outs) i'' u'' codes2 []
                C Hlt Hops Em eq_refl) as SB.
  pose proof C as C0. unfold CBS in C0. destruct C0 as ((HU & _) & _).
  pose proof (HR _ HU) as R. lia.
Qed.

End RtBudS.
