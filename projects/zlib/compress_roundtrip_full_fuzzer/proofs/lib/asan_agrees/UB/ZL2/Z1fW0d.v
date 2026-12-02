(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.Z1fW0d — Z1 and I3b's base at the windowBits whose window comes from the header: 0, 16 and 32
      (pc-inflate,           ;        I4c). NEW.

    A handle opened with windowBits 0 (zlib), 16 (gzip) or 32 (auto-detect) has wbits 0 until HEAD reads the
    stream's first two bytes. Its twin is the handle opened with windowBits [wb + kcF wb F], [kcF wb F] the window those
    two bytes set (15 for the gzip magic where gzip is allowed, else the zlib header's CINFO + 8, capped at 15):
    ZL2/UB.ZL2.Z1fW0c.zrun_w0h runs every session the same from both handles, and the one-call decodes carry over.
    - [Z1A_w0]:                                's conclusion at the wbits-0 handle, with the base premise at the twin;
    - [i3b_w0]:                                 at the twin, for a J1 stream: the base [Z1A_w0] needs, with every other
      premise at the wbits-0 handle;
    - [z1_w0]: the two together: every premise at the wbits-0 handle, link 1's r3 (RT_DIST_STMT3) the only open
      statement, as for the nonzero windowBits. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.Z5Fin.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.Z5Close.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZW0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3Top.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I4bS2l31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bTop31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fS2n31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fZ31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fTop31a.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fInit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fW0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fW0b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.Z1fW0c.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.DeclIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n expanded *)

(** The twin's window: the one the stream's first two bytes set at this windowBits' wrap. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition kcF (wb : Z) (F : list Z) : Z := kcof (iwrap wb) (hof F).

Lemma kcF_rng : forall wb F, 8 <= kcF wb F <= 15.
Proof. intros wb F. apply kcof_rng. Qed.

(** ** The twin handle *)

Lemma iwb0_cases : forall wb, iwb_ok wb -> iwbits wb = 0 -> wb = 0 \/ wb = 16 \/ wb = 32.
Proof.
  intros wb H Hz. apply iwb_ok_cases in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst wb; vm_compute in Hz;
    first [left; reflexivity | right; left; reflexivity | right; right; reflexivity | discriminate Hz].
Qed.

Lemma twin_wb : forall wb kc, (wb = 0 \/ wb = 16 \/ wb = 32) -> 8 <= kc <= 15 ->
  iwrap (wb + kc) = iwrap wb /\ iwbits (wb + kc) = kc /\ iwb_zga (wb + kc).
Proof.
  intros wb kc Hw Hk.
  assert (K : kc = 8 \/ kc = 9 \/ kc = 10 \/ kc = 11 \/ kc = 12 \/ kc = 13 \/ kc = 14 \/ kc = 15) by lia.
  destruct Hw as [-> | [-> | ->]];
    repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst kc;
    (split; [reflexivity | split; [reflexivity | unfold iwb_zga, iwb_zg, iwb_auto; lia]]).
Qed.

Lemma inflateReset_wk : forall S z k k',
  inflateReset ivar_ref (iset_wbits S k) z
  = (iset_wbits (fst (fst (inflateReset ivar_ref (iset_wbits S k') z))) k,
     snd (fst (inflateReset ivar_ref (iset_wbits S k') z)), snd (inflateReset ivar_ref (iset_wbits S k') z)).
Proof.
  intros S z k k'. unfold inflateReset, inflateResetKeep, inflateStateCheck.
  cbn [is_mode iset_wbits iset_wnext iset_whave iset_wsize].
  destruct ((is_mode S <? HEAD) || (SYNC <? is_mode S)); reflexivity.
Qed.

Lemma iwb_mk : forall (ptr : Type) s z (p : ptr) w k, UB.R2W.ZW0.iwb (mkIState s z p w) k = mkIState (iset_wbits s k) z p w.
Proof. reflexivity. Qed.

(** The handle opened at [wb + kc] is the wbits-0 handle with wbits [kc]. Every step keeps the fresh state folded:
    a conversion that unfolds it does not finish. *)
Lemma initW_twin : forall j wb kc, iwbits wb = 0 -> iwrap (wb + kc) = iwrap wb -> iwbits (wb + kc) = kc ->
  initW j (wb + kc) = (iset_wbits (fst (initW j wb)) kc, snd (initW j wb)).
Proof.
  intros j wb kc H0 Hr Hb. unfold initW, initW_pre. rewrite Hr, Hb, H0. rewrite (inflateReset_wk _ iz0 kc 0).
  reflexivity.
Qed.

Lemma iW_eta : forall (ptr : Type) j (p : ptr) wb, iW j p wb = mkIState (fst (initW j wb)) (snd (initW j wb)) p None.
Proof. reflexivity. Qed.

Lemma fstp : forall {A B : Type} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma sndp : forall {A B : Type} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma iW_twin : forall (ptr : Type) j (p : ptr) wb kc, iwbits wb = 0 -> iwrap (wb + kc) = iwrap wb ->
  iwbits (wb + kc) = kc -> iW j p (wb + kc) = UB.R2W.ZW0.iwb (iW j p wb) kc.
Proof.
  intros ptr j p wb kc H0 Hr Hb. rewrite !iW_eta, iwb_mk, (initW_twin j wb kc H0 Hr Hb), fstp, sndp.
  reflexivity.
Qed.

Lemma iW_bits0 : forall (ptr : Type) j (p : ptr) wb, is_bits (ii_x (iW j p wb)) = 0 /\ is_hold (ii_x (iW j p wb)) = 0.
Proof. intros ptr j p wb. split; reflexivity. Qed.

(** The wbits-0 handle and its twin, as a pair between calls. *)
Lemma iW_S0h : forall (ptr : Type) j (p : ptr) wb F, iwb_ok wb -> iwbits wb = 0 -> Forall (fun b => 0 <= b < 256) F ->
  S0h (hof F) (kcF wb F) (ii_x (iW j p wb)) /\ is_bits (ii_x (iW j p wb)) = 0.
Proof.
  intros ptr j p wb F Hok H0 HF. destruct (iW_bits0 ptr j p wb) as (B0 & H00). split; [| exact B0].
  split; [apply iW_wsize|]. left.
  split; [apply iW_mode|]. split; [rewrite iW_wbits; exact H0|].
  split; [rewrite iW_wrap; destruct (iwb0_cases wb Hok H0) as [-> | [-> | ->]]; discriminate|].
  split; [rewrite iW_wrap; reflexivity|]. split; [exact (hof_rng F HF)|]. left. split; [exact B0 | exact H00].
Qed.

(** ** Z1 at the wbits-0 handle *)

Theorem Z1A_w0 : forall (D : Z) (ptr : Type) (p : ptr) wb (F x : list Z) (ops : list (@ziopF ptr))
    (i' : istate ptr) (u codes outs : list Z),
    iwb_ok wb -> iwbits wb = 0 -> D <= 2 ^ kcF wb F ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p wb) F x -> UB.ZL2.I4bS2l31.BaseD31 D (iW [] p (wb + kcF wb F)) F x -> zlength x < 2 ^ 31 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 31) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_ref (iW [] p wb) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).
Proof.
  intros D ptr p wb F x ops i' u codes outs Hok H0 HDW Dd HBs Hx31 HB HL Hf Hao Hx Ha Er.
  destruct (iW_S0h ptr [] p wb F Hok H0 HB) as (HS & B0).
  pose proof (kcF_rng wb F) as Kr.
  set (kc := kcF wb F) in *.
  destruct (twin_wb wb kc (iwb0_cases wb Hok H0) Kr) as (Tr & Tb & Tz).
  pose proof (iW_twin ptr [] p wb kc H0 Tr Tb) as Et.
  pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p (wb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
  rewrite Tb in HSt.
  set (i0 := iW [] p wb) in *.
  assert (Dk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p (wb + kc)) F x).
  { rewrite Et. intros a. destruct (Dd a) as (i1 & msg & E1). rewrite <- zstep_nf_ref in E1.
    destruct (zstep_dec_w0h ivar_ref i0 F (zlength x) (Some a) Z_NO_FLUSH kc HS B0 HB _ _ _ _ _ E1) as (i1' & E1').
    exists i1', msg. rewrite <- zstep_nf_ref. exact E1'. }
  destruct Hf as (rest & Hrest).
  assert (EF : [] ++ [] ++ zfed ops ++ rest = F) by exact Hrest.
  destruct (zrun_w0h ivar_ref ops i0 [] (hof F) kc F [] rest HS HB eq_refl EF
              ltac:(intros _; rewrite B0; reflexivity)) as (R1 & R2 & R3).
  rewrite Er in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
  destruct (zrun ivar_ref (UB.R2W.ZW0.iwb i0 kc) [] ops) as [[[ik uk] ck] ok] eqn:Ek. cbn [fst snd] in R1, R2, R3.
  subst uk ck ok. rewrite <- Et in Ek.
  exact (UB.ZL2.Z1fZ31.Z1A_closedz31 D kc ltac:(lia) HDW ptr (iW [] p (wb + kc)) F x ops ik u codes outs HSt Dk HBs Hx31
           HB HL (ex_intro _ rest Hrest) Hao Hx Ha Ek).
Qed.

(** P6a (pc-inflate           ): Z1A_w0 at every session size: the base is         's BaseD at the twin (every room
    below 2^64), no |x| < 2^31, |F| and each room below 2^64 (UB.ZL2.Z1fZ31.Z1A_closedz64). *)
Theorem Z1A_w0_64 : forall D (ptr : Type) (p : ptr) wb F x (ops : list (@ziopF ptr))
    (i' : istate ptr) (u codes outs : list Z),
    iwb_ok wb -> iwbits wb = 0 -> D <= 2 ^ kcF wb F ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p wb) F x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD D (iW [] p (wb + kcF wb F)) F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_ref (iW [] p wb) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).
Proof.
  intros D ptr p wb F x ops i' u codes outs Hok H0 HDW Dd HBs HB HL Hf Hao Hx Ha Er.
  destruct (iW_S0h ptr [] p wb F Hok H0 HB) as (HS & B0).
  pose proof (kcF_rng wb F) as Kr.
  set (kc := kcF wb F) in *.
  destruct (twin_wb wb kc (iwb0_cases wb Hok H0) Kr) as (Tr & Tb & Tz).
  pose proof (iW_twin ptr [] p wb kc H0 Tr Tb) as Et.
  pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p (wb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
  rewrite Tb in HSt.
  set (i0 := iW [] p wb) in *.
  assert (Dk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p (wb + kc)) F x).
  { rewrite Et. intros a. destruct (Dd a) as (i1 & msg & E1). rewrite <- zstep_nf_ref in E1.
    destruct (zstep_dec_w0h ivar_ref i0 F (zlength x) (Some a) Z_NO_FLUSH kc HS B0 HB _ _ _ _ _ E1) as (i1' & E1').
    exists i1', msg. rewrite <- zstep_nf_ref. exact E1'. }
  destruct Hf as (rest & Hrest).
  assert (EF : [] ++ [] ++ zfed ops ++ rest = F) by exact Hrest.
  destruct (zrun_w0h ivar_ref ops i0 [] (hof F) kc F [] rest HS HB eq_refl EF
              ltac:(intros _; rewrite B0; reflexivity)) as (R1 & R2 & R3).
  rewrite Er in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
  destruct (zrun ivar_ref (UB.R2W.ZW0.iwb i0 kc) [] ops) as [[[ik uk] ck] ok] eqn:Ek. cbn [fst snd] in R1, R2, R3.
  subst uk ck ok. rewrite <- Et in Ek.
  exact (UB.ZL2.Z1fZ31.Z1A_closedz64 D kc ltac:(lia) HDW ptr (iW [] p (wb + kc)) F x ops ik u codes outs HSt Dk HBs
           HB HL (ex_intro _ rest Hrest) Hao Hx Ha Ek).
Qed.

(** ** I3b's base at the twin, for a J1 stream *)

(** The stream's header sets the twin's window to the stream's own window, or above it (gzip: 15). *)
Lemma j1_kc : forall f w F x wb, J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w wb -> iwb_ok wb -> iwbits wb = 0 ->
  Forall (fun b => 0 <= b < 256) F ->
  RtGlueIface.rt_iwb_ok f w (wb + kcF wb F) /\ 0 <= j1_weff w <= kcF wb F.
Proof.
  intros f w F x wb HJ Hrt Hok H0 HB. pose proof (iwb0_cases wb Hok H0) as W3.
  destruct HJ as (Hwin & HJ). destruct f; cbn [RtGlueIface.rt_iwb_ok j1_window_ok] in Hrt, Hwin |- *; hnf in HJ.
  - exfalso. lia.
  - assert (We : 9 <= j1_weff w <= 15) by (unfold j1_weff; destruct (Z.eqb_spec w 8); lia).
    destruct HJ as (b0 & b1 & body & ad & Hfr & Hb0 & Hb1 & Hok' & Hci & _ & _).
    hnf in Hfr. destruct Hok' as (Hcm & _).
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Base.u8_id b0 Hb0) in Hci, Hcm.
    assert (N0 : nth 0 F 0 = b0) by (rewrite Hfr; reflexivity).
    assert (L0 : Z.land (hof F) 255 = b0) by (rewrite <- N0; apply hof_lo; exact HB).
    assert (Ng : (hof F =? 35615) = false).
    { apply Z.eqb_neq. intros E. rewrite E in L0. change (Z.land 35615 255) with 31 in L0.
      rewrite <- L0 in Hcm. cbv in Hcm. discriminate Hcm. }
    assert (Kf : kcF wb F = j1_weff w).
    { unfold kcF, kcof, kof. rewrite Ng, andb_false_r, L0, Hci. lia. }
    rewrite Kf. split; [| lia]. destruct W3 as [-> | [-> | ->]]; lia.
  - destruct HJ as (hd & body & Hfr & _).
    assert (Hh : hof F = 35615) by (unfold hof; rewrite Hfr; reflexivity).
    assert (We : j1_weff w = w) by (unfold j1_weff; destruct (Z.eqb_spec w 8); lia).
    destruct W3 as [-> | [-> | ->]]; [exfalso; lia | |].
    + assert (Kf : kcF 16 F = 15) by (unfold kcF, kcof, kof; rewrite Hh; reflexivity).
      rewrite Kf, We. split; lia.
    + assert (Kf : kcF 32 F = 15) by (unfold kcF, kcof, kof; rewrite Hh; reflexivity).
      rewrite Kf, We. split; lia.
Qed.

Theorem i3b_w0 : UB.ZL2.I3bTop31.RT_DIST_STMT3 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x wb,
    iwb_ok wb -> iwbits wb = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p wb) F x ->
    J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w wb -> zlength F <= 4294967290 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 -> hdr_ok wb F ->
    UB.ZL2.I4bS2l31.BaseD31 (2 ^ kcF wb F) (iW [] p (wb + kcF wb F)) F x.
Proof.
  intros RT3 ptr p f w F x wb Hok H0 Hdec HJ Hrt HF5 HB HF Hhd.
  destruct (j1_kc f w F x wb HJ Hrt Hok H0 HB) as (Hrt' & Hw).
  destruct (iW_S0h ptr [] p wb F Hok H0 HB) as (HS & B0).
  pose proof (kcF_rng wb F) as Kr.
  set (kc := kcF wb F) in *.
  destruct (twin_wb wb kc (iwb0_cases wb Hok H0) Kr) as (Tr & Tb & Tz).
  pose proof (iW_twin ptr [] p wb kc H0 Tr Tb) as Et.
  pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p (wb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
  rewrite Tb in HSt.
  set (i0 := iW [] p wb) in *.
  assert (Dk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p (wb + kc)) F x).
  { rewrite Et. intros a. destruct (Hdec a) as (i1 & msg & E1). rewrite <- zstep_nf_slow in E1.
    destruct (zstep_dec_w0h ivar_slow i0 F (zlength x) (Some a) Z_NO_FLUSH kc HS B0 HB _ _ _ _ _ E1) as (i1' & E1').
    exists i1', msg. rewrite <- zstep_nf_slow. exact E1'. }
  assert (Hhd' : hdr_ok (wb + kc) F) by (unfold hdr_ok in *; rewrite Tr; exact Hhd).
  exact (UB.ZL2.Z1fTop31a.i3b_topz31 RT3 ptr p f w F x (wb + kc) kc ltac:(lia)
           (UB.R2W.Z5Fin.TRAV_of_14 UB.R2W.Z5Close.TRAV14_ok) HSt Dk HJ Hrt' HF5 Tz HB HF Hhd' Hw).
Qed.

(** ** Both: Z1 at the wbits-0 handle of a J1 stream *)

Theorem z1_w0 : UB.ZL2.I3bTop31.RT_DIST_STMT3 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x wb (ops : list (@ziopF ptr)) (i' : istate ptr)
    (u codes outs : list Z),
    iwb_ok wb -> iwbits wb = 0 -> J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w wb -> zlength F <= 4294967290 ->
    hdr_ok wb F -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p wb) F x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p wb) F x -> zlength x < 2 ^ 31 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 31) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_ref (iW [] p wb) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).
Proof.
  intros RT3 ptr p f w F x wb ops i' u codes outs Hok H0 HJ Hrt HF5 Hhd Dd Ds Hx31 HB HL Hf Hao Hx Ha Er.
  exact (Z1A_w0 (2 ^ kcF wb F) ptr p wb F x ops i' u codes outs Hok H0 (Z.le_refl _) Dd
           (i3b_w0 RT3 ptr p f w F x wb Hok H0 Ds HJ Hrt HF5 HB HL Hhd) Hx31 HB HL Hf Hao Hx Ha Er).
Qed.

(** ** P6b (pc-inflate           ): the same at every session size, from r3 at every size (RT_DIST_STMT64, the RT
    side's P6b). No 2^31 / 2^32 cap: |F| <= 2^64 - 6 (RT_DIST_STMT64), each room below 2^64, |x| + room below 2^64; the harness passes at
    most 64 KiB per call and a file below 2^63 bytes. *)
Theorem i3b_w0_64 : UB.ZL2.I3bTop31.RT_DIST_STMT64 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x wb,
    iwb_ok wb -> iwbits wb = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p wb) F x ->
    J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w wb ->
    Forall (fun b => 0 <= b < 256) F -> zlength F <= (rt_bud - 6) -> hdr_ok wb F ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.BaseD (2 ^ kcF wb F) (iW [] p (wb + kcF wb F)) F x.
Proof.
  intros RT ptr p f w F x wb Hok H0 Hdec HJ Hrt HB HF Hhd.
  destruct (j1_kc f w F x wb HJ Hrt Hok H0 HB) as (Hrt' & Hw).
  destruct (iW_S0h ptr [] p wb F Hok H0 HB) as (HS & B0).
  pose proof (kcF_rng wb F) as Kr.
  set (kc := kcF wb F) in *.
  destruct (twin_wb wb kc (iwb0_cases wb Hok H0) Kr) as (Tr & Tb & Tz).
  pose proof (iW_twin ptr [] p wb kc H0 Tr Tb) as Et.
  pose proof (UB.ZL2.Z1fInit.hstartF_iW ptr [] p (wb + kc) (iwb_zga_ok _ Tz) ltac:(rewrite Tb; lia)) as HSt.
  rewrite Tb in HSt.
  set (i0 := iW [] p wb) in *.
  assert (Dk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p (wb + kc)) F x).
  { rewrite Et. intros a. destruct (Hdec a) as (i1 & msg & E1). rewrite <- zstep_nf_slow in E1.
    destruct (zstep_dec_w0h ivar_slow i0 F (zlength x) (Some a) Z_NO_FLUSH kc HS B0 HB _ _ _ _ _ E1) as (i1' & E1').
    exists i1', msg. rewrite <- zstep_nf_slow. exact E1'. }
  assert (Hhd' : hdr_ok (wb + kc) F) by (unfold hdr_ok in *; rewrite Tr; exact Hhd).
  exact (UB.ZL2.Z1fTop31a.i3b_topz64 RT ptr p f w F x (wb + kc) kc ltac:(lia)
           (UB.R2W.Z5Fin.TRAV_of_14 UB.R2W.Z5Close.TRAV14_ok) HSt Dk HJ Hrt' Tz HB HF Hhd' Hw).
Qed.

Theorem z1_w0_64 : UB.ZL2.I3bTop31.RT_DIST_STMT64 ->
  forall (ptr : Type) (p : ptr) (f : j1_fmt) w F x wb (ops : list (@ziopF ptr)) (i' : istate ptr)
    (u codes outs : list Z),
    iwb_ok wb -> iwbits wb = 0 -> J1Frame f w F x -> RtGlueIface.rt_iwb_ok f w wb ->
    hdr_ok wb F -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zdecH (iW [] p wb) F x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.zsdecH (iW [] p wb) F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F <= (rt_bud - 6) ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    zrun ivar_ref (iW [] p wb) [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).
Proof.
  intros RT ptr p f w F x wb ops i' u codes outs Hok H0 HJ Hrt Hhd Dd Ds HB HL Hf Hao Hx Ha Er.
  exact (Z1A_w0_64 (2 ^ kcF wb F) ptr p wb F x ops i' u codes outs Hok H0 (Z.le_refl _) Dd
           (i3b_w0_64 RT ptr p f w F x wb Hok H0 Ds HJ Hrt HB HL Hhd) HB ltac:(lia) Hf Hao Hx Ha Er).
Qed.

End RtBudS.
