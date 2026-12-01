(* SCRATCH (runs/zero12v-body link 2, job zero12v-body / B142; rule 9).  Soundness of the preparation addQ (ZCov):
   the facts it adds to a leaf hold when the extra atom facts hold at the leaf and the target's seeded conditions and
   windows hold in the TARGET environment renv E r (r the cover's renaming, which addQ does not change).  With ZInv.Qgf /
   Qgt this discharges the in-row preparations once HG holds in the target environment. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge LinExit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZCov.
Import ListNotations.
Open Scope Z_scope.

Lemma ren_addQ : forall A Q L, ren_of base_ps [] Q (addQ A Q L) = ren_of base_ps [] Q L.
Proof. intros A Q L. reflexivity. Qed.

Lemma conds_Forall : forall E l, conds_ok E l -> Forall (acond_ok E) l.
Proof. intros E l. induction l as [|c t IH]; intros H; [constructor|]. destruct H as [H1 H2]. constructor; [exact H1|exact (IH H2)]. Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.

Theorem addQ_ok : forall E L ms A Q, st_okB segs E L ms -> atoms_ok E A ->
  conds_ok (renv E (ren_of base_ps [] Q L)) (f_conds (ss_facts (bss Q))) ->
  lfacts_ok (renv E (ren_of base_ps [] Q L)) (xs_le (bxx Q)) ->
  st_okB segs E (addQ A Q L) ms.
Proof.
intros E L ms A Q HS HA HC HL.
set (r := ren_of base_ps [] Q L) in *.
pose proof (st_facts segs E L ms HS) as HG. pose proof (st_lfacts segs E L ms HS) as HLF.
pose proof (lf_all_ok E _ _ HG HLF) as HF.
destruct HS as [[HF0 HX] HR].
assert (HLe : lfacts_ok E (flat_map (fun p => opt_pair (lsubst (ss_facts (bss L)) (lf_all (ss_facts (bss L)) (xs_le (bxx L))) r (fst p),
                                                       lsubst (ss_facts (bss L)) (lf_all (ss_facts (bss L)) (xs_le (bxx L))) r (snd p))) (xs_le (bxx Q)))).
{ unfold lfacts_ok in HL |- *. rewrite Forall_forall in HL |- *. intros q Hq. apply in_flat_map in Hq as (p & Hp & Hq).
  pose proof (HL p Hp) as H1.
  destruct (lsubst _ _ r (fst p)) as [a'|] eqn:Ea; [|destruct Hq].
  destruct (lsubst _ _ r (snd p)) as [b'|] eqn:Eb; [|destruct Hq].
  destruct Hq as [<-|[]]. cbn [fst snd].
  rewrite <- (lsubst_sound E _ _ r _ _ HG HF Ea), <- (lsubst_sound E _ _ r _ _ HG HF Eb). exact H1. }
pose proof HX as (HLF0 & _).
split; [split|].
- destruct HF0 as (Hf & H2 & H3 & H4 & H5 & H6 & Hr & H8 & (HGa & HGc & HGl)).
  unfold st_okF. cbn [addQ bss bx_e sx_ss ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts f_atoms f_conds f_alias].
  do 8 (split; [assumption|]). split; [exact (atoms_ok_app E _ _ HA HGa)|]. split; [|exact HGl].
  apply conds_ok_app; [|exact HGc].
  apply conds_Forall in HC. rewrite Forall_forall in HC |- *. intros c' Hc'. apply in_map_iff in Hc' as (c & <- & Hc).
  pose proof (HC c Hc) as H. unfold acond_ok in H |- *. cbn [ac_c ac_a ac_b]. rewrite <- !subst_denot. exact H.
- cbn [addQ bss bx_e sx_ss sx_x ss_mem bxx xs_rs]. exact (ext_ok_lf segs E _ _ _ _ HX (lfacts_app E _ _ HLF0 HLe)).
- exact HR.
Qed.
End s.
