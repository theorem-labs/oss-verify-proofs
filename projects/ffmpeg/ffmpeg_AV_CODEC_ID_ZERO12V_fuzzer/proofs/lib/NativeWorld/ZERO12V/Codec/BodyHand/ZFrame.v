(* SCRATCH (runs/v210x-body-hand link 2; rule 9).  Frame bound of the ZERO12V loop nest: ported by script from AURA2's A2Frame
   (plane mids are the plane starts; the got word is at rA 18 = s2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZCov.
Import ListNotations.
Open Scope Z_scope.
Definition pl_in (ps : list nat) : bool := forallb (fun n => existsb (Nat.eqb n) ps) [AY; YEND; AU; UEND; AV; VEND].

Definition frameN (y0 y1 u0 u1 v0 v1 g sp : Z) (m m' : word -> option byte) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> ~ (y0 <= a < y1) -> ~ (u0 <= a < u1) -> ~ (v0 <= a < v1) -> ~ (g <= a < g + 4) -> ~ (sp <= a < sp + 72) ->
  m' (Z_to_bv 64 a) = m (Z_to_bv 64 a).
Definition frE (E : env) (m m' : word -> option byte) : Prop :=
  frameN (u E AY) (u E YEND) (u E AU) (u E UEND) (u E AV) (u E VEND) (u E (rA 19)) (u E (rA 2)) m m'.
Definition in_pl (G : facts) (F : list (lin * lin)) (p : lin * lin) (lo : nat) (mid : lin) (hi : nat) : bool :=
  lin_le G F ([lo], 0) mid && lin_le G F mid (fst p) && lin_le G F (snd p) ([hi], 0).
Definition fr_chk (L : bx) : bool :=
  let G := ss_facts (bss L) in let F := xs_le (bxx L) in
  forallb (fun p => in_pl G F p AY ([AY], 0) YEND || in_pl G F p AU ([AU], 0) UEND || in_pl G F p AV ([AV], 0) VEND) (xbB L) &&
  forallb (fun t => let '(b, _, _, wl, wh) := t in
     (wh <=? wl) || (match b with Some n => Nat.eqb n (rA 19) | None => false end && (wl =? 0) && (wh =? 4))
     || (match b with Some n => Nat.eqb n (rA 2) | None => false end && (0 <=? wl) && (wh <=? 72))) (skB L).

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Lemma frame_bound : forall E P ms m m', st_okB segs E P ms -> fr_chk P = true -> frameS E (skB P) (xbB P) m m' -> frE E m m'.
Proof.
intros E P ms m m' HS H Hf a Ha Ny Nu Nv Ng Ns. apply Hf; [exact Ha|]. unfold fr_chk in H. apply andb_prop in H as [H1 H2].
pose proof (st_facts _ _ _ _ HS) as G. pose proof (st_lfacts _ _ _ _ HS) as F.
split.
- intros [[[[b lo] hi] wl] wh] Ht. rewrite forallb_forall in H2. pose proof (H2 _ Ht) as Hb. cbn beta iota in Hb.
  apply orb_true_iff in Hb as [Hb|Hb]; [apply orb_true_iff in Hb as [Hb|Hb]; [apply Z.leb_le in Hb; lia|]|].
  + repeat rewrite andb_true_iff in Hb. destruct Hb as ((Hb & Hl) & Hh). apply Z.eqb_eq in Hl, Hh. subst wl wh.
    destruct b as [n|]; [|discriminate]. apply Nat.eqb_eq in Hb. subst n. cbn [base_val]. change (bv_unsigned (ew E (rA 19))) with (u E (rA 19)). lia.
  + repeat rewrite andb_true_iff in Hb. destruct Hb as ((Hb & Hl) & Hh). apply Z.leb_le in Hl, Hh.
    destruct b as [n|]; [|discriminate]. apply Nat.eqb_eq in Hb. subst n. cbn [base_val]. change (bv_unsigned (ew E (rA 2))) with (u E (rA 2)). lia.
- intros p Hp. rewrite forallb_forall in H1. pose proof (H1 _ Hp) as Hq. unfold in_pl in Hq.
  repeat rewrite orb_true_iff in Hq. repeat rewrite andb_true_iff in Hq.
  destruct Hq as [[((Q0 & Q1) & Q2)|((Q0 & Q1) & Q2)]|((Q0 & Q1) & Q2)];
  pose proof (lin_le_sound _ _ _ _ _ G F Q0) as L0; pose proof (lin_le_sound _ _ _ _ _ G F Q1) as L1'; pose proof (lin_le_sound _ _ _ _ _ G F Q2) as L2;
  assert (L1 := Z.le_trans _ _ _ L0 L1'); clear L0 L1';
  unfold lden at 1 in L1; unfold lden at 2 in L2; cbn [fst snd asum] in L1, L2; unfold uat in L1, L2;
  change (bv_unsigned (ew E ?n)) with (u E n) in L1, L2; lia.
Qed.
Lemma frE_trans : forall E m1 m2 m3, frE E m1 m2 -> frE E m2 m3 -> frE E m1 m3.
Proof. intros E m1 m2 m3 A B a Ha N1 N2 N3 N4 N5. rewrite (B a Ha N1 N2 N3 N4 N5). exact (A a Ha N1 N2 N3 N4 N5). Qed.
Lemma frE_agree : forall ps E E' m m', agree_on ps E E' -> pl_in ps = true -> existsb (Nat.eqb (rA 19)) ps = true ->
  existsb (Nat.eqb (rA 2)) ps = true ->
  frE E m m' -> frE E' m m'.
Proof.
intros ps E E' m m' HA Hp Hg Hs H. unfold pl_in in Hp. rewrite forallb_forall in Hp.
assert (U : forall n, existsb (Nat.eqb n) ps = true -> u E' n = u E n) by (intros n Hn; exact (agree_u ps E E' n HA (inb_ok _ _ Hn))).
unfold frE. rewrite (U (rA 19) Hg), (U (rA 2) Hs), !U by (apply Hp; cbn; tauto). exact H.
Qed.
End s.
Section ck. Context {fx : FPState}.
Lemma frchk_ok : forallb fr_chk [gf_st; gt_st 0; gt_st 1; gt_st 2; gt_st 3; gt_st 4; yret_st; uret_st; latch_st] = true /\
  existsb (Nat.eqb (rA 19)) base_ps = true /\ existsb (Nat.eqb (rA 2)) base_ps = true /\ pl_in base_ps = true.
Proof. vm_compute. repeat split. Qed.
End ck.
