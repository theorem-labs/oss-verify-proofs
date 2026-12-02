(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2IH3iiR — IH3 (ii) carried from the slow machine to the reference machine (pc-inflate,           , DRAFT
    r0), along the route IH2 took (Z1fFinS31 then Z1fZ31):
    - [ii_slowA]: Z_FINISH calls in the session allowed, through the fixop map (I4bFinS.run_fin: equal unread and
      output, related codes, over the session and over the session plus the next call);
    - [ii_grantedH31] / [ii_refz31]: the reference machine, through Z1fZ1A.run5A (equal unread, codes and output).
    The next call is read off a whole run by [zrun_snoc]. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ5Z1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2n31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fFinS31.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH3ii.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Runs over an append *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma zrun_app : forall {ptr} iv (i : istate ptr) u ops1 ops2,
  zrun iv i u (ops1 ++ ops2) =
    let '(i1, u1, c1, o1) := zrun iv i u ops1 in
    let '(i2, u2, c2, o2) := zrun iv i1 u1 ops2 in (i2, u2, c1 ++ c2, o1 ++ o2).
Proof.
  intros ptr iv i u ops1. revert i u. induction ops1 as [|o ops1 IH]; intros i u ops2.
  - cbn [app zrun]. destruct (zrun iv i u ops2) as [[[i2 u2] c2] o2]. reflexivity.
  - cbn [app zrun]. destruct (zstep iv i (u ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[i1 used] outb] rc] m].
    rewrite IH. destruct (zrun iv i1 (skipn (Z.to_nat used) (u ++ zf_extra o)) ops1) as [[[i3 u3] c3] o3].
    destruct (zrun iv i3 u3 ops2) as [[[i2 u2] c2] o2]. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma zrun_snoc : forall {ptr} iv (i : istate ptr) u ops o i' u' codes outs i1 used outb rc m,
  zrun iv i u ops = (i', u', codes, outs) ->
  zstep iv i' (u' ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m) ->
  zrun iv i u (ops ++ [o]) = (i1, skipn (Z.to_nat used) (u' ++ zf_extra o), codes ++ [rc], outs ++ (outb ++ [])).
Proof. intros ptr iv i u ops o i' u' codes outs i1 used outb rc m E1 E2. rewrite zrun_app, E1. cbn [zrun]. rewrite E2. reflexivity. Qed.

Lemma Forall2_snoc : forall {A B} (R : A -> B -> Prop) l1 l2 a b,
  Forall2 R (l1 ++ [a]) (l2 ++ [b]) -> length l1 = length l2 -> R a b.
Proof.
  intros A B R. induction l1 as [|x l1 IH]; intros l2 a b H L; destruct l2 as [|y l2]; cbn in L; try discriminate L.
  - cbn in H. inversion H. assumption.
  - cbn in H. inversion H as [|? ? ? ? _ H2]; subst. exact (IH l2 a b H2 ltac:(lia)).
Qed.

Lemma CREL_noend : forall cs ds, Forall2 CREL cs ds -> ~ In Z_STREAM_END cs -> ~ In Z_STREAM_END ds.
Proof.
  intros cs ds H. induction H as [|c d cs ds Hc _ IH]; intros N; [intros X; exact X|].
  intros [E | Hin].
  - apply N. left. destruct Hc as [-> | (_ & X)]; [exact E | rewrite E in X; discriminate X].
  - apply IH; [intros X; apply N; right; exact X | exact Hin].
Qed.

(** ** The statements *)

Definition II_stmtA {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (o : @ziopF ptr) (i' : istate ptr)
    (codes outs : list Z) i1 used outb rc m,
    Z1fS2n31.HStartF WB i -> zsdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> zf_extra o = [] ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ [o]) ->
    zf_fl o <> Z_BLOCK -> zf_fl o <> Z_TREES ->
    zrun ivar_slow i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zstep ivar_slow i' [] (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m) ->
    rc = Z_STREAM_END \/ outb <> [].

Definition II_stmtR {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (o : @ziopF ptr) (i' : istate ptr)
    (codes outs : list Z) i1 used outb rc m,
    Z1fS2n31.HStartF WB i -> zdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> zf_extra o = [] ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ [o]) ->
    zf_fl o <> Z_BLOCK -> zf_fl o <> Z_TREES ->
    zrun ivar_ref i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zstep ivar_ref i' [] (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m) ->
    rc = Z_STREAM_END \/ outb <> [].

(** ** Z_FINISH calls in the session: the fixop map *)

Theorem ii_slowA : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, (II_stmtA (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW T L ptr i F x ops o i' codes outs i1 used outb rc m HS Hdec HB0 Hx31 HFr HF Hall Hext
    Hao Hbnd Hal HBl HTr Erun NE E.
  pose proof (Z1fS2n31.S2_finalWFz64 D WB HWB HDW T L ptr) as S2.
  set (opsN := map fixop ops). set (oN := fixop o).
  assert (HmapN : map fixop (ops ++ [o]) = opsN ++ [oN]) by (unfold opsN, oN; rewrite map_app; reflexivity).
  assert (HaoN : Forall (fun o => 0 < zf_ao o < 2 ^ 64) (opsN ++ [oN])).
  { rewrite <- HmapN. apply Forall_map. exact Hao. }
  assert (HbndN : Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (opsN ++ [oN])).
  { rewrite <- HmapN. apply Forall_map. exact Hbnd. }
  assert (HalN : Forall (fun o => zf_alloc o <> None) (opsN ++ [oN])).
  { rewrite <- HmapN. apply Forall_map. exact Hal. }
  assert (HflN : Forall (fun o => zf_fl o <> Z_FINISH) (opsN ++ [oN])).
  { rewrite <- HmapN. apply Forall_map. apply Forall_forall. intros o0 _. apply fixfl_nofin. }
  assert (HallN : zfed opsN = F) by (unfold opsN; rewrite zfed_fix; exact Hall).
  assert (HextN : zf_extra oN = []) by exact Hext.
  assert (Hfed1 : exists rest, zfed opsN ++ rest = F) by (exists []; rewrite app_nil_r; exact HallN).
  assert (Hfed2 : exists rest, zfed (opsN ++ [oN]) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app. cbn [map concat]. rewrite HextN, !app_nil_r.
    exact HallN. }
  pose proof HaoN as HaoN'. apply Forall_app in HaoN' as [HaoN1 _].
  pose proof HbndN as HbndN'. apply Forall_app in HbndN' as [HbndN1 _].
  pose proof HalN as HalN'. apply Forall_app in HalN' as [HalN1 _].
  pose proof HflN as HflN'. apply Forall_app in HflN' as [HflN1 _].
  pose proof Hal as Hal'. apply Forall_app in Hal' as [Hal1 _].
  assert (HR0 : HR i i).
  { destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & Hw). split; [intros X; exfalso; exact (X Hw)|].
    split; [intros X; exfalso; exact (X Hw) | left; reflexivity]. }
  destruct (zrun ivar_slow i [] opsN) as [[[iN uN] codesN] outsN] eqn:EN.
  destruct (S2 i F x opsN iN uN codesN outsN HS Hdec HB0 HFr HF Hfed1 (ltac:(eapply Forall_impl; [| exact HaoN1]; intros ? ?; cbv beta in *; lia) : Forall (fun o : ziopF => 0 < zf_ao o < 2 ^ 64) opsN) HbndN1 HalN1 HflN1 EN)
    as (G1 & _ & _).
  destruct (run_fin ops i i [] i' [] codes outs iN uN codesN outsN HR0 Hal1 Erun EN G1) as (U1 & O1 & CR1).
  subst uN outsN.
  destruct (zstep ivar_slow iN [] (zf_ao oN) (zf_alloc oN) (zf_fl oN)) as [[[[iN1 usedN] outbN] rcN] mN] eqn:EN1.
  pose proof (CREL_noend codes codesN CR1 NE) as NEN.
  assert (HBlN : zf_fl oN <> Z_BLOCK).
  { unfold oN, fixop. cbn [zf_fl]. destruct (fixfl_cases (zf_fl o)) as [(_ & ->) | (_ & ->)]; [exact HBl | discriminate]. }
  assert (HTrN : zf_fl oN <> Z_TREES).
  { unfold oN, fixop. cbn [zf_fl]. destruct (fixfl_cases (zf_fl o)) as [(_ & ->) | (_ & ->)]; [exact HTr | discriminate]. }
  pose proof (Z2IH3ii.ii_slow D WB HWB HDW T L ptr i F x opsN oN iN codesN outs iN1 usedN outbN rcN mN HS Hdec HB0
                Hx31 HFr HF HallN HextN HaoN HbndN HalN HflN HBlN HTrN EN NEN EN1) as IIN.
  assert (E' : zstep ivar_slow i' ([] ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m))
    by (rewrite Hext; exact E).
  assert (EN1' : zstep ivar_slow iN ([] ++ zf_extra oN) (zf_ao oN) (zf_alloc oN) (zf_fl oN)
                 = (iN1, usedN, outbN, rcN, mN)) by (rewrite HextN; exact EN1).
  pose proof (zrun_snoc ivar_slow i [] ops o i' [] codes outs i1 used outb rc m Erun E') as EF.
  pose proof (zrun_snoc ivar_slow i [] opsN oN iN [] codesN outs iN1 usedN outbN rcN mN EN EN1') as ENF.
  rewrite <- HmapN in ENF.
  destruct (S2 i F x (opsN ++ [oN]) _ _ _ _ HS Hdec HB0 HFr HF Hfed2 (ltac:(eapply Forall_impl; [| exact HaoN]; intros ? ?; cbv beta in *; lia) : Forall (fun o : ziopF => 0 < zf_ao o < 2 ^ 64) (opsN ++ [oN])) HbndN HalN HflN
              ltac:(rewrite <- HmapN; exact ENF)) as (G2 & _ & _).
  destruct (run_fin (ops ++ [o]) i i [] _ _ _ _ _ _ _ _ HR0 Hal EF ENF G2) as (_ & O2 & CR2).
  apply app_inv_head in O2. rewrite !app_nil_r in O2. subst outbN.
  pose proof (Forall2_snoc CREL codes codesN rc rcN CR2 (Forall2_length CR1)) as Crc.
  destruct IIN as [Hend | Hout]; [left | right; exact Hout].
  destruct Crc as [-> | (_ & X)]; [exact Hend | rewrite Hend in X; discriminate X].
Qed.

(** ** The reference machine: run5A *)

Section IIR.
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

Lemma NR_of_good : forall codes, Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes ->
  Forall (fun c => ~ RCODE c) codes.
Proof.
  intros codes C. eapply Forall_impl; [| exact C]. intros c Hc. unfold RCODE.
  destruct Hc as [-> | [-> | ->]]; cbv; intros [X | [X | X]]; discriminate X.
Qed.

Theorem ii_grantedH31 : forall D, (S2W_stmtAz64 (ptr := ptr)) D WB -> (II_stmtA (ptr := ptr)) D WB ->
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (o : @ziopF ptr) (i' : istate ptr)
    (codes outs : list Z) i1 used outb rc m,
    Z1fS2n31.HStartF WB i -> zdecH i F x -> BaseD D i F x -> zlength x < 2 ^ 64 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    zfed ops = F -> zf_extra o = [] ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) (ops ++ [o]) ->
    Forall (fun o => zf_alloc o <> None) (ops ++ [o]) ->
    zf_fl o <> Z_BLOCK -> zf_fl o <> Z_TREES ->
    zrun ivar_ref i [] ops = (i', [], codes, outs) -> ~ In Z_STREAM_END codes ->
    zstep ivar_ref i' [] (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m) ->
    rc = Z_STREAM_END \/ outb <> [].
Proof.
  intros D S2 IIA i F x ops o i' codes outs i1 used outb rc m HS Dd HBs Hx31 HB HL Hall Hext Hao Hx Ha HBl HTr
    Er NE E.
  pose proof (Z1fZ5Z1.dec_ref_slowH WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP i F x HS Dd) as Ds.
  pose proof Hao as Hao'. apply Forall_app in Hao' as [Hao1 _].
  pose proof Hx as Hx'. apply Forall_app in Hx' as [Hx1 _].
  pose proof Ha as Ha'. apply Forall_app in Ha' as [Ha1 _].
  assert (Hf1 : exists rest, zfed ops ++ rest = F) by (exists []; rewrite app_nil_r; exact Hall).
  assert (Hf2 : exists rest, zfed (ops ++ [o]) ++ rest = F).
  { exists []. unfold zfed in *. rewrite map_app, concat_app. cbn [map concat]. rewrite Hext, !app_nil_r. exact Hall. }
  destruct (zrun ivar_slow i [] ops) as [[[is' us] codess] outss] eqn:Es.
  destruct (S2 i F x ops is' us codess outss HS Ds HBs HB HL Hf1 Hao1 Hx1 Ha1 Es) as (C1 & _ & _).
  destruct (run5A WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP H_KEEPa ops i i [] i' [] codes outs is' us codess outss
              (INV_startA WB i HS) Ha1 Er Es (NR_of_good _ C1))
    as (U1 & K1 & O1).
  subst us codess outss.
  destruct (zstep ivar_slow is' [] (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[is1 useds] outbs] rcs] ms] eqn:Es1.
  pose proof (IIA i F x ops o is' codes outs is1 useds outbs rcs ms HS Ds HBs Hx31 HB HL Hall Hext Hao Hx Ha HBl
                HTr Es NE Es1) as IIS.
  assert (E' : zstep ivar_ref i' ([] ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) = (i1, used, outb, rc, m))
    by (rewrite Hext; exact E).
  assert (Es1' : zstep ivar_slow is' ([] ++ zf_extra o) (zf_ao o) (zf_alloc o) (zf_fl o) = (is1, useds, outbs, rcs, ms))
    by (rewrite Hext; exact Es1).
  pose proof (zrun_snoc ivar_ref i [] ops o i' [] codes outs i1 used outb rc m Er E') as ERF.
  pose proof (zrun_snoc ivar_slow i [] ops o is' [] codes outs is1 useds outbs rcs ms Es Es1') as ESF.
  destruct (S2 i F x (ops ++ [o]) _ _ _ _ HS Ds HBs HB HL Hf2 Hao Hx Ha ESF) as (C2 & _ & _).
  destruct (run5A WB HWB LEAVE H_GZ H_PH H_PHC H_KEEP H_KEEPa (ops ++ [o]) i i [] _ _ _ _ _ _ _ _
              (INV_startA WB i HS) Ha ERF ESF (NR_of_good _ C2))
    as (_ & K2 & O2).
  apply app_inj_tail in K2 as [_ ->]. apply app_inv_head in O2. rewrite !app_nil_r in O2. subst outbs.
  exact IIS.
Qed.
End IIR.

(** ** Closed *)

Theorem ii_refz31 : forall D WB : Z, 0 < WB <= 15 -> D <= 2 ^ WB -> forall ptr : Type, (II_stmtR (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW ptr.
  pose proof (Z5Fin.TRAV_of_14 Z5Close.TRAV14_ok) as T. pose proof ZLeaveUI.leave_ui as L.
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  assert (HKa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w _ E w1 Ed; exact (proj2 (I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed)).
  intros i F x ops o i' codes outs i1 used outb rc m HS Dd HBs Hx31 HB HL Hall Hext Hao Hx Ha HBl HTr Er NE E.
  exact ((ii_grantedH31 (ptr := ptr)) WB HWB L (FMT_dispatch Z_NO_FLUSH) (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C) K HKa D
           (S2_finalWAz64 D WB HWB HDW T L ptr) (ii_slowA D WB HWB HDW T L ptr)
           i F x ops o i' codes outs i1 used outb rc m HS Dd HBs Hx31 HB HL Hall Hext Hao Hx Ha HBl HTr Er NE E).
Qed.

End RtBudS.
