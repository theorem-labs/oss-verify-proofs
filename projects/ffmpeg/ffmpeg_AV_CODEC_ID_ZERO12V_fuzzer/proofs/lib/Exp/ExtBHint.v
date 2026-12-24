(* Experiment 4 (harness-structures): ExtBLoop's loop rule with a supplied renaming hint.
   loop_check_b computes the back-edge renaming with LoopCov.mk_ren, which renames only atoms held directly
   (SOff n 0) in a register at the head.  A loop whose invariant needs an atom that no register holds (a
   strength-reduced loop's remaining-iteration count, here decode_frame's column-pair count) cannot be
   covered.  loop_check_bh takes, besides the loopspecB, a hint  h : ren  that is put in front of mk_ren's
   renaming.  The soundness proof is loop_sound_b's: bcovers_sound holds for ANY renaming (the parameters are
   still checked fixed by ss_coversA's fixedb test), so nothing new is trusted. *)
From Stdlib Require Import ZArith NArith List Lia Bool Wf_nat.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop.
Import ListNotations.
Open Scope Z_scope.

Definition back_okBH (h : ren) (P : bx) (m : bmeas) (ps : list nat) (L : bx) : bool :=
let s := h ++ mk_ren ps (bss P) (bss L) in
let G := ss_facts (bss L) in
bcovers ps s P L && bmeas_dec G (lf_all G (xs_le (bxx L))) s m.

Section lc. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition loop_check_bh (h : ren) (ls : loopspecB) : option (list bx) :=
let P := lsb_inv ls in
let pc := ss_pc (bss P) in
if forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls) then
match exploreB segs tbl (lsb_fuel ls) (pc :: lsb_stops ls) (lsb_depth ls) P with
| None => None
| Some leaves =>
  if forallb (fun L => if Z.eqb (ss_pc (bss L)) pc then back_okBH h P (lsb_meas ls) (lsb_params ls) L
                       else existsb (Z.eqb (ss_pc (bss L))) (lsb_stops ls)) leaves
  then Some (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) else None
end
else None.

Hypothesis Htbl : table_ok segs tbl.

Theorem loop_sound_bh : forall h ls exits, loop_check_bh h ls = Some exits ->
  forall E ms, st_okB segs E (lsb_inv ls) ms ->
  exists L ms' E', In L exits /\ msteps segs ms ms' /\ st_okB segs E' L ms'
    /\ (forall n, In n (lsb_params ls) -> ew E' n = ew E n) /\ ed E' = ed E.
Proof.
intros h ls exits Hck. unfold loop_check_bh in Hck.
set (P := lsb_inv ls) in *. set (pc := ss_pc (bss P)) in *. set (stops := pc :: lsb_stops ls) in *.
destruct (forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls)) eqn:Hpre; [|discriminate].
apply andb_prop in Hpre as [Hps Hml]. rewrite forallb_forall in Hps.
destruct (exploreB segs tbl (lsb_fuel ls) stops (lsb_depth ls) P) as [leaves|] eqn:Hex; [|discriminate].
destruct (forallb _ leaves) eqn:Hall; [|discriminate]. injection Hck as <-. rewrite forallb_forall in Hall.
assert (Hind : forall n E ms, brank E (lsb_meas ls) = n -> st_okB segs E P ms ->
  exists L ms' E', In L (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) /\ msteps segs ms ms'
    /\ st_okB segs E' L ms' /\ (forall n, In n (lsb_params ls) -> ew E' n = ew E n) /\ ed E' = ed E).
{ intros n. induction n as [n IH] using (well_founded_induction lt_wf). intros E ms Hn HS.
  destruct (exploreB_sound segs tbl Htbl _ _ _ P leaves E ms Hex HS) as (L & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _).
  assert (Hpar1 : forall p, In p (lsb_params ls) -> ew E1 p = ew E p).
  { intros p Hp. apply (proj1 HA1). apply Nat.ltb_lt. exact (Hps p Hp). }
  pose proof (Hall L HL) as HLok.
  destruct (Z.eqb (ss_pc (bss L)) pc) eqn:Hpc.
  - unfold back_okBH in HLok. apply andb_prop in HLok as [Hcov Hdec].
    set (s := h ++ mk_ren (lsb_params ls) (bss P) (bss L)) in *.
    destruct (bcovers_sound segs _ s P L E1 ms1 Hcov HS1) as (HP & Hpar & Hed).
    pose proof HS1 as (((_ & _ & _ & _ & _ & _ & _ & _ & HG) & (HF & _)) & _).
    pose proof (bmeas_dec_sound E1 _ _ s (lsb_meas ls) HG (lf_all_ok E1 _ _ HG HF) Hdec) as Hlt.
    rewrite (brank_agree _ E E1 _ HA1 Hml) in Hlt.
    destruct (IH (brank (renv E1 s) (lsb_meas ls)) ltac:(lia) (renv E1 s) ms1 eq_refl HP)
      as (L2 & ms2 & E2 & HL2 & Hm2 & HS2 & Hpar2 & Hed2).
    exists L2, ms2, E2. split; [exact HL2|]. split; [eapply msteps_trans; eauto|]. split; [exact HS2|].
    split; [intros x Hx; rewrite (Hpar2 x Hx), (Hpar x Hx); exact (Hpar1 x Hx) | rewrite Hed2, Hed; exact (proj2 HA1)].
  - exists L, ms1, E1. split; [apply filter_In; split; [exact HL | rewrite Hpc; reflexivity]|].
    split; [exact Hm1|]. split; [exact HS1|]. split; [exact Hpar1 | exact (proj2 HA1)]. }
intros E ms HS. exact (Hind _ E ms eq_refl HS).
Qed.
End lc.

Print Assumptions loop_sound_bh.
