(** * W5D.RtbaChkA — the two checked-range premises of FUZZJ for ASan, at RTBA (      ,           ;           s4, rows
      O7 / O8 of        's OPEN list).  NEW.
    - [chkm_move_RTBA]: text 4's CHKM_MOVE (g-residue          ZL2W/RtM2MemAX l.208, RtRunInitKA's), word for word at
      chkmR := ZL2W/RtMemsetAXJK.chkmAX RTBA and envR := envAX at RTBA (slot5_B, rt_cstatic, flag5_B, allowBA).
      chkmAX's bound and its n = 0 / stack / caller-block disjuncts move by arithmetic (sp' <= sp <= A <= A',
      A' + n' <= A + n); its ff-slot disjunct (forall Σ, ART Σ m -> In (ff, 5) (frames Σ)) moves from m to m' because
      every ART RTBA state at m' is one at m: art_facts' af_frame from m' back to m at sp' (the two agree outside the
      munched [sp', sp), which lies in aclient(.., sp'); [lo, sp) is writable in m by envAX's stk, so wmono m' m;
      rt_sp0 is l_sp0 LAY at every ART RTBA state, so sp0 - STACK_WIN <= lo <= sp').
    - [chkok_RTBA]: text 5's CHKOK (                      ZL2W/RtM2FileAX l.191, RtMemcpyKAX's), word for word:
      n = 0 is vacuous; for 0 < n, acc is given and W5D/RtbaLiftV.rtba_shw gives qc_words and region_in_mem.
    The imports are text 5's (ZL2W/RtM2FileAX's block, verbatim), so every name reads as there. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes FP MState Mem Frame Cells Step Exec ImageA RzCPS
  Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtMemcpyKAX RtMemsetAXJK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section RtbaChk.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState.
Local Notation psegs := RtImageA.rta_psegs.
Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA)
                         (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation chkmR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtMemsetAXJK.chkmAX RTBA (St := St)).

(** O8: text 5's CHKOK at RTBA *)
Theorem chkok_RTBA : forall Σ m p n, ART RTBA Σ m -> 0 <= n <= 2^40 ->
  (0 < n -> acc psegs m p n /\ rng_class RTBA Σ p n) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtMemcpyKAX.IQK.chk_ok m p n.
Proof.
  intros Σ m p n H Hn Hpre.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtMemcpyKAX.IQK.chk_ok,
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtMemcpyKAX.IQK.rng_ok,
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtMemcpyKAX.IQK.qc_words.
  destruct (Z.eq_dec n 0) as [E|Hn0].
  - subst n. split; [intros i Hi; lia|]. split; intros Hq; lia.
  - destruct (Hpre ltac:(lia)) as (ACC & RC).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.rtba_shw Σ m p n H ltac:(lia) RC) as (QC & RIM).
    split; [exact ACC|]. split; [exact QC|]. intros _. split; [exact RIM| lia].
Qed.

(** every ART RTBA state at m' is one at m, when m' only changed the stack window [sp', sp) above the env's floor *)
Lemma art_back_RTBA : forall (Σ0 Σ : rts RTBA) (m m' : mem) (lo spl sph : Z),
  ART RTBA Σ0 m -> ART RTBA Σ m' -> rt_sp0 RTBA Σ0 - STACK_WIN_X <= lo -> lo <= spl -> spl <= sph -> sph <= USTACK_TOP ->
  stk psegs m lo sph ->
  munch [(spl, sph)] m m' -> ART RTBA Σ m.
Proof.
  intros Σ0 Σ m m' lo spl sph H0 H Hsp0 Hlo Hss Htop STK HM.
  assert (E : rt_sp0 RTBA Σ = rt_sp0 RTBA Σ0).
  { cbn [rt_sp0 RtbArA.RTBA]. unfold sp0_B.
    rewrite (RtbArA.rtba_lay Σ m' H), (RtbArA.rtba_lay Σ0 m H0). reflexivity. }
  apply (@af_frame RTBA (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA CE__ AR__ LAY) Σ m' m spl H).
  - rewrite E. unfold STACK_WIN_X in Hsp0. unfold STACK_WIN. lia.
  - intros a Hna. symmetry. apply HM. cbn [outside]. split; [| exact I].
    intros Hin. apply Hna. left. lia.
  - intros x Hx.
    destruct (Z_lt_le_dec (bv_unsigned x) spl) as [Hlt|Hge];
      [| destruct (Z_lt_le_dec (bv_unsigned x) sph) as [Hlt2|Hge2]].
    + assert (Ex : m' x = m x) by (apply HM; cbn [outside]; split; [lia| exact I]).
      unfold wview in Hx |- *. rewrite Ex in Hx. exact Hx.
    + destruct STK as (_ & _ & STK). destruct (STK (bv_unsigned x) ltac:(lia)) as (W & _).
      replace (wa (bv_unsigned x)) with x in W; [exact W|].
      unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|apply bv_unsigned_in_range].
    + assert (Ex : m' x = m x) by (apply HM; cbn [outside]; split; [lia| exact I]).
      unfold wview in Hx |- *. rewrite Ex in Hx. exact Hx.
Qed.

(** O7: text 4's CHKM_MOVE at RTBA *)
Theorem chkm_move_RTBA : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmR c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmR c s m' sp' A' n'.
Proof.
  intros c s m m' O sp sp' tp lo A n A' n' HE Hlo HC Hsp HA HAn Hn' HM HW HI.
  destruct HE as (Σ0 & AR0 & _ & STK & LOSP & _ & SP0 & _ & _ & CB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & SPB & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtMemsetAXJK.chkmAX in *.
  destruct HC as (HB & [H0|[(H1 & H2)|[(p & k & Hin & H1 & H2)|(H1 & H2 & HF)]]]).
  - split; [lia|]. left. lia.
  - split; [lia|]. right; left. split; lia.
  - split; [lia|]. right; right; left. exists p, k. split; [exact Hin|]. split; lia.
  - split; [lia|]. right; right; right. split; [lia|]. split; [lia|].
    intros Σ HΣ. apply HF.
    apply (art_back_RTBA Σ0 Σ m m' lo (bv_unsigned sp') (bv_unsigned sp)); try assumption.
    pose proof (bv_unsigned_in_range _ sp) as R. unfold USTACK_TOP. unfold UTOP in *. lia.
Qed.
End RtbaChk.
