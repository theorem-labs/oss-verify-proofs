(* Experiment 6 (harness-structures): bridges between an engine leaf and the next cut point's state, for
   hand-composed loop nests (route H).  All image-independent.
   - st_okB_agree: st_okB survives a change of environment above the state's atoms;
   - env_set / st_okB_env_set: name a value by a fresh atom k (E extended at k);
   - set_regB / st_okB_set_reg: replace a register's term by another of the same value (e.g. the fresh atom);
   - add_factsB / st_okB_add_facts: add range facts and linear facts that hold (proved by hand, e.g. by nia);
   then ExtBDef.bcovers / ExtBLoop.bcovers_sound covers the next cut point's state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop.
Import ListNotations.
Open Scope Z_scope.

Definition env_set (E : env) (k : nat) (w : word) : env :=
  mkEnv (fun n => if Nat.eqb n k then w else ew E n) (ed E).
Lemma env_set_agree : forall E k w, env_agree k E (env_set E k w).
Proof.
intros E k w. split; [|reflexivity]. intros n Hn. cbn. destruct (Nat.eqb n k) eqn:H; [apply Nat.eqb_eq in H; lia|reflexivity].
Qed.

Definition set_regB (s : bx) (i : nat) (v : sv) : bx :=
  let ss := bss s in
  BX (SX (mkSST (ss_pc ss) (sr_upd (ss_regs ss) i v) (ss_fregs ss) (ss_mem ss) (ss_resv ss) (ss_facts ss)) (bxx s))
     (bx_d s) (bx_w s) (bx_n s) (bx_fl s).
Definition add_factsB (s : bx) (A : list (nat * afact)) (F : list (lin * lin)) : bx :=
  let ss := bss s in let G := ss_facts ss in
  BX (SX (mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss)
            (mkFacts (A ++ f_atoms G) (f_conds G) (f_alias G))) (XS (xs_rs (bxx s)) (xs_le (bxx s) ++ F)))
     (bx_d s) (bx_w s) (bx_n s) (bx_fl s).

Lemma atoms_ok_app : forall E a b, atoms_ok E a -> atoms_ok E b -> atoms_ok E (a ++ b).
Proof. intros E a b Ha Hb. induction a as [|[n f] t IH]; [exact Hb|]. destruct Ha as [H1 H2]. split; [exact H1 | exact (IH H2)]. Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.

Lemma st_okB_agree : forall k E E' s ms, st_okB segs E s ms -> env_agree k E E' ->
  ss_atoms_ltF k (bss s) = true -> mem_atoms_lt k (ss_mem (bss s)) = true -> b_atoms_lt k s = true ->
  bx_w s = [] -> bx_n s = [] -> st_okB segs E' s ms.
Proof.
intros k E E' s ms [[HF HX] [HD _]] HA Hss Hm Hb Hw Hn.
unfold b_atoms_lt in Hb. repeat rewrite andb_true_iff in Hb. destruct Hb as (((Hx & Hd) & _) & _).
split; [split|].
- exact (st_okF_agree segs k E E' _ ms HF HA Hss).
- exact (ext_ok_agree segs k E E' _ _ _ HA Hm Hx HX).
- split; [|rewrite Hw, Hn; split; constructor].
  rewrite Forall_forall in HD |- *. rewrite forallb_forall in Hd. intros x Hin.
  apply (xdata_agree segs k E E' _ _ _ x HA Hm); [| exact (Hd x Hin) | exact (HD x Hin)].
  unfold x_atoms_lt in Hx. apply andb_prop in Hx as [Hx _]. rewrite forallb_forall in Hx |- *.
  intros y Hy. pose proof (Hx y Hy) as H. repeat rewrite andb_true_iff in H. destruct H as ((H1 & H2) & _).
  rewrite H1, H2. reflexivity.
Qed.

Lemma st_okB_set_reg : forall E s ms i v, st_okB segs E s ms -> (0 < i < 32)%nat ->
  sv_denot E v = sv_denot E (nth i (ss_regs (bss s)) (SLit 0)) -> st_okB segs E (set_regB s i v) ms.
Proof.
intros E s ms i v [[HF HX] HR] Hi Hv. split; [split|]; [| exact HX | exact HR].
destruct HF as (Hf & H2 & H3 & H4 & H5 & H6 & Hr & H8 & H9).
unfold st_okF. cbn [set_regB bss bx_e sx_ss ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts].
do 6 (split; [assumption|]). split; [|split; assumption].
intros r. specialize (Hr r). unfold sr_get in *. destruct (bv_eqb r 0) eqn:H0; [exact Hr|].
rewrite nth_sr_upd. destruct (Nat.eqb (ridx r) i) eqn:Hri; [|exact Hr].
apply Nat.eqb_eq in Hri. rewrite Hr, Hri, Hv. reflexivity.
Qed.

Lemma st_okB_add_facts : forall E s ms A F, st_okB segs E s ms -> atoms_ok E A -> lfacts_ok E F ->
  st_okB segs E (add_factsB s A F) ms.
Proof.
intros E s ms A F [[HF HX] HR] HA HL.
pose proof HX as (HLF & _).
split; [split|].
- destruct HF as (Hf & H2 & H3 & H4 & H5 & H6 & Hr & H8 & (HGa & HGc & HGl)).
  unfold st_okF. cbn [add_factsB bss bx_e sx_ss ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts f_atoms f_conds f_alias].
  do 8 (split; [assumption|]). split; [exact (atoms_ok_app E _ _ HA HGa)|]. split; assumption.
- cbn [add_factsB bss bx_e sx_ss sx_x ss_mem]. exact (ext_ok_lf segs E _ _ _ _ HX (lfacts_app E _ _ HLF HL)).
- exact HR.
Qed.
End s.
