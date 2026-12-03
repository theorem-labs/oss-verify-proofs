(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2IH3iiiR — IH3 context (iii): Z_FINISH and the reference machine (pc-inflate,           ;       ).
    After ZL2/Z2IH3iiS (ii_slow_seqA, ii_seq_grantedH31, ii_ref_seqz31): Z_FINISH reaches the slow machine as a
    Z_NO_FLUSH call through the fixop map (I4bFinS.run_fin), and the reference machine runs as the slow one
    (run5A). Both read the codes of a session through the whole-frame S2 chain (Z1fS2n31.S2_finalWFz64 /
    S2_finalWAz64) over the frame E; the progress itself is Z2IH3iii.iii_slow_seq over the prefix F. *)

From Stdlib Require Import ZArith List Bool Lia.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Call.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Leave.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRet.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Fin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.Z5Close.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZLeaveUI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2k.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2k.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3iiR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3iiS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3iii.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition IIIS_stmtA {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (E XE F x : list Z) (ops more : list (@ziopF ptr)) (i' : istate ptr) (codes outs : list Z)
    i'' u'' codes2 outs2,
    Z1fS2n31.HStartF WB i -> zsdecH i E XE -> BaseD D i E XE -> zlength XE < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) E -> zlength E < rt_bud ->
    Z2IH3iii.zsdecS i F x -> BaseD D i F x -> zlength x <= zlength XE -> zlength F + 4 < rt_bud ->
    (exists rest, F ++ rest = E) ->
    zfed ops = F -> Forall (fun o => zf_extra o = []) more ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zlength XE + zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
    zrun ivar_slow i [] ops = (i', [], codes, outs) -> zlength outs < zlength x ->
    zrun ivar_slow i' [] more = (i'', u'', codes2, outs2) -> (512 <= length more)%nat ->
    Forall (fun o => zf_ao o < 2 ^ 32) more ->
    outs2 <> [].

Definition IIIS_stmtR {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (E XE F x : list Z) (ops more : list (@ziopF ptr)) (i' : istate ptr) (codes outs : list Z)
    i'' u'' codes2 outs2,
    Z1fS2n31.HStartF WB i -> zdecH i E XE -> BaseD D i E XE -> zlength XE < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) E -> zlength E < rt_bud ->
    Z2IH3iii.zsdecS i F x -> BaseD D i F x -> zlength x <= zlength XE -> zlength F + 4 < rt_bud ->
    (exists rest, F ++ rest = E) ->
    zfed ops = F -> Forall (fun o => zf_extra o = []) more ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zlength XE + zf_ao o < 2 ^ 64) (ops ++ more) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ more) ->
    zrun ivar_ref i [] ops = (i', [], codes, outs) -> zlength outs < zlength x ->
    zrun ivar_ref i' [] more = (i'', u'', codes2, outs2) -> (512 <= length more)%nat ->
    Forall (fun o => zf_ao o < 2 ^ 32) more ->
    outs2 <> [].

Theorem iii_slow_seqA : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  Z2IH3iiS.BT_STOP_DECR_S -> Z2IH3iiS.BT_RANGE -> forall ptr : Type, (IIIS_stmtA (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW T L HC HRg ptr i E XE F x ops more i' codes outs i'' u'' codes2 outs2 HS Hdec HB0 HX31 HEr HE
    HdS HBS Hxle HF4 HFE Hall Hext Hao Hbnd Hal Erun Hlt Em Hlen Hm32.
  pose proof (Z1fS2n31.S2_finalWFz64 D WB HWB HDW T L ptr) as S2.
  set (opsN := map fixop ops). set (moreN := map fixop more).
  assert (HmapN : map fixop (ops ++ more) = opsN ++ moreN) by (unfold opsN, moreN; rewrite map_app; reflexivity).
  assert (HaoN : Forall (fun o => 0 < zf_ao o < 2 ^ 64) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. exact Hao. }
  assert (HbndN : Forall (fun o => zlength XE + zf_ao o < 2 ^ 64) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. exact Hbnd. }
  assert (HbndxN : Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (opsN ++ moreN)).
  { eapply Forall_impl; [| exact HbndN]. intros o Ho. cbv beta in Ho |- *. lia. }
  assert (HalN : Forall (fun o => zf_alloc o <> None) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. exact Hal. }
  assert (HflN : Forall (fun o => zf_fl o <> Z_FINISH) (opsN ++ moreN)).
  { rewrite <- HmapN. apply Forall_map. apply Forall_forall. intros o0 _. apply fixfl_nofin. }
  assert (HallN : zfed opsN = F) by (unfold opsN; rewrite zfed_fix; exact Hall).
  assert (HextN : Forall (fun o => zf_extra o = []) moreN) by (unfold moreN; apply Forall_map; exact Hext).
  assert (Hz2 : zfed (opsN ++ moreN) = F).
  { unfold zfed. rewrite map_app, concat_app. fold (zfed opsN). fold (zfed moreN).
    rewrite (Z2IH3iiS.zfed_nil_extra moreN HextN), app_nil_r. exact HallN. }
  assert (Hfed1 : exists rest, zfed opsN ++ rest = E).
  { destruct HFE as (r & Er). exists r. rewrite HallN. exact Er. }
  assert (Hfed2 : exists rest, zfed (opsN ++ moreN) ++ rest = E).
  { destruct HFE as (r & Er). exists r. rewrite Hz2. exact Er. }
  pose proof HaoN as HaoN'. apply Forall_app in HaoN' as [HaoN1 _].
  pose proof HbndN as HbndN'. apply Forall_app in HbndN' as [HbndN1 _].
  pose proof HalN as HalN'. apply Forall_app in HalN' as [HalN1 _].
  pose proof HflN as HflN'. apply Forall_app in HflN' as [HflN1 _].
  pose proof Hal as Hal'. apply Forall_app in Hal' as [Hal1 _].
  assert (HR0 : HR i i).
  { destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & Hw). split; [intros X; exfalso; exact (X Hw)|].
    split; [intros X; exfalso; exact (X Hw) | left; reflexivity]. }
  destruct (zrun ivar_slow i [] opsN) as [[[iN uN] codesN] outsN] eqn:EN.
  destruct (S2 i E XE opsN iN uN codesN outsN HS Hdec HB0 HEr HE Hfed1 HaoN1 HbndN1 HalN1 HflN1 EN)
    as (G1 & _ & _).
  destruct (run_fin ops i i [] i' [] codes outs iN uN codesN outsN HR0 Hal1 Erun EN G1) as (U1 & O1 & CR1).
  subst uN outsN.
  destruct (zrun ivar_slow iN [] moreN) as [[[iN2 uN2] c2N] o2N] eqn:EN2.
  assert (HlenN : (512 <= length moreN)%nat) by (unfold moreN; rewrite length_map; exact Hlen).
  assert (Hx31 : zlength x < 2 ^ 64) by lia.
  pose proof (Z2IH3iii.iii_slow_seq D WB HWB HDW T L HC HRg ptr i F x opsN moreN iN codesN outs iN2 uN2 c2N o2N HS
                HdS HBS Hx31 HF4 HallN HextN HaoN HbndxN HalN HflN EN Hlt EN2 HlenN
                ltac:(unfold moreN; apply Forall_map; exact Hm32)) as IIN.
  assert (EF : zrun ivar_slow i [] (ops ++ more) = (i'', u'', codes ++ codes2, outs ++ outs2))
    by (rewrite Z2IH3iiR.zrun_app, Erun, Em; reflexivity).
  assert (ENF : zrun ivar_slow i [] (map fixop (ops ++ more)) = (iN2, uN2, codesN ++ c2N, outs ++ o2N))
    by (rewrite HmapN, Z2IH3iiR.zrun_app, EN, EN2; reflexivity).
  destruct (S2 i E XE (opsN ++ moreN) _ _ _ _ HS Hdec HB0 HEr HE Hfed2 HaoN HbndN HalN HflN
              ltac:(rewrite <- HmapN; exact ENF)) as (G2 & _ & _).
  destruct (run_fin (ops ++ more) i i [] _ _ _ _ _ _ _ _ HR0 Hal EF ENF G2) as (_ & O2 & _).
  apply app_inv_head in O2. subst o2N. exact IIN.
Qed.

Section IIISR.
Context {ptr : Type}.
Variable WB : Z.
Hypothesis HWB : 0 < WB <= 15.
Hypothesis LEAVE : leave_ui_stmt.
Hypothesis H_GZ : forall w, FMT w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> FMT w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> FMT w1).
Hypothesis H_PH : forall w, FMT w -> PHz w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHz w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHz w1).
Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).
Hypothesis H_KEEP : forall w, FMT w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1) /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).
Hypothesis H_KEEPa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1.

Theorem iii_seq_grantedH31 : forall D, (S2W_stmtAz64 (ptr := ptr)) D WB -> (IIIS_stmtA (ptr := ptr)) D WB -> (IIIS_stmtR (ptr := ptr)) D WB.
Proof.
  intros D S2 IIA i E XE F x ops more i' codes outs i'' u'' codes2 outs2 HS Dd HBs HX31 HB HL HdS HBS Hxle HF4 HFE
    Hall Hext Hao Hx Ha Er Hlt Em Hlen Hm32.
  pose proof (Z1fZ5Z1.dec_ref_slowH WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP i E XE HS Dd) as Ds.
  pose proof Hao as Hao'. apply Forall_app in Hao' as [Hao1 _].
  pose proof Hx as Hx'. apply Forall_app in Hx' as [Hx1 _].
  pose proof Ha as Ha'. apply Forall_app in Ha' as [Ha1 _].
  assert (Hz2 : zfed (ops ++ more) = F).
  { unfold zfed. rewrite map_app, concat_app. fold (zfed ops). fold (zfed more).
    rewrite (Z2IH3iiS.zfed_nil_extra more Hext), app_nil_r. exact Hall. }
  assert (Hf1 : exists rest, zfed ops ++ rest = E) by (destruct HFE as (r & Er'); exists r; rewrite Hall; exact Er').
  assert (Hf2 : exists rest, zfed (ops ++ more) ++ rest = E)
    by (destruct HFE as (r & Er'); exists r; rewrite Hz2; exact Er').
  destruct (zrun ivar_slow i [] ops) as [[[is' us] codess] outss] eqn:Es.
  destruct (S2 i E XE ops is' us codess outss HS Ds HBs HB HL Hf1 Hao1 Hx1 Ha1 Es) as (C1 & _ & _).
  destruct (run5A WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP H_KEEPa ops i i [] i' [] codes outs is' us codess outss
              (INV_startA WB i HS) Ha1 Er Es (Z2IH3iiR.NR_of_good _ C1)) as (U1 & K1 & O1).
  subst us codess outss.
  destruct (zrun ivar_slow is' [] more) as [[[is2 us2] cs2] os2] eqn:Es2.
  pose proof (IIA i E XE F x ops more is' codes outs is2 us2 cs2 os2 HS Ds HBs HX31 HB HL HdS HBS Hxle HF4 HFE Hall
                Hext Hao Hx Ha Es Hlt Es2 Hlen Hm32) as IIS.
  assert (ERF : zrun ivar_ref i [] (ops ++ more) = (i'', u'', codes ++ codes2, outs ++ outs2))
    by (rewrite Z2IH3iiR.zrun_app, Er, Em; reflexivity).
  assert (ESF : zrun ivar_slow i [] (ops ++ more) = (is2, us2, codes ++ cs2, outs ++ os2))
    by (rewrite Z2IH3iiR.zrun_app, Es, Es2; reflexivity).
  destruct (S2 i E XE (ops ++ more) _ _ _ _ HS Ds HBs HB HL Hf2 Hao Hx Ha ESF) as (C2 & _ & _).
  destruct (run5A WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP H_KEEPa (ops ++ more) i i [] _ _ _ _ _ _ _ _
              (INV_startA WB i HS) Ha ERF ESF (Z2IH3iiR.NR_of_good _ C2)) as (_ & K2 & O2).
  apply app_inv_head in K2. apply app_inv_head in O2. subst cs2 os2. exact IIS.
Qed.
End IIISR.

Theorem iii_ref_seqz31 : forall D WB : Z, 0 < WB <= 15 -> D <= 2 ^ WB -> Z2IH3iiS.BT_STOP_DECR_S ->
  Z2IH3iiS.BT_RANGE -> forall ptr : Type, (IIIS_stmtR (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW HC HR ptr.
  pose proof (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) as T. pose proof ZLeaveUI.leave_ui as L.
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  assert (HKa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w _ E w1 Ed; exact (proj2 (I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed)).
  exact ((iii_seq_grantedH31 (ptr := ptr)) WB HWB L (FMT_dispatch Z_NO_FLUSH) (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C) K HKa D
           (S2_finalWAz64 D WB HWB HDW T L ptr) (iii_slow_seqA D WB HWB HDW T L HC HR ptr)).
Qed.

End RtBudS.
