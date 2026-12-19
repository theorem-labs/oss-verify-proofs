(* SCRATCH (runs/zero12v-body, job zero12v-body link 5 / B142; PLAYBOOK rule 9: not a checked result).
   ZERO12V: the single machine step at CLD 0x95138 (`ld a0,-468(a0)`, a0 = 0x35134) that loads the 8-byte constant
   KCONST from image read-only data at RO_Z = 0x34f60.  Method (no generic-segment computation over image data):
   the step is run symbolically on a MINIMAL state (the leaf's registers, no facts, one read-only region at RO_Z whose
   chunk is the literal KCONST); that region is sound from rod_m (memory there reads as the image) and IMG (the 8 image
   bytes, a concrete fact about the image discharged for zsegs at the end); the step's frame (empty write window) gives
   pointwise-equal memory, which carries the full leaf state over to cld2_st. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vBody.  (* pipe1: code/data sites by name (layer lint) *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZEng.
Import ListNotations.
Open Scope Z_scope.

Definition RO_Z : Z := CA_z12_kconst.   (* = ZSpec.RO_Z *)
Definition rcv : region := mkRegion None CA_z12_kconst CA_z12_kconst_end CA_z12_kconst CA_z12_kconst [mkChunk CA_z12_kconst (CVal 8 (SLit KCONST))].

Section k. Context {fx : FPState}.
Definition L0 : bx := nth 0 proLeaves pro_inv.
Definition ssm : sstate := mkSST CLD (ss_regs (bss L0)) (ss_fregs (bss L0)) [rcv] None (mkFacts [] [] []).
Definition ssm' : sstate := mkSST CLD2 (ss_regs (bss cld2_st)) (ss_fregs (bss L0)) [rcv] None (mkFacts [] [] []).
Lemma cld_eq : forall segs, sym_stepF segs dtbl ssm = SRun ssm'.
Proof. intros segs. vm_compute. reflexivity. Qed.
Lemma L0_shape : proLeaves = [L0] /\ ss_pc (bss L0) = CLD /\ ss_resv (bss L0) = None /\
  bss cld2_st = mkSST CLD2 (ss_regs (bss cld2_st)) (ss_fregs (bss L0)) (ss_mem (bss L0)) None (ss_facts (bss L0)) /\
  bxx cld2_st = bxx L0 /\ bx_d cld2_st = bx_d L0 /\ bx_w cld2_st = bx_w L0 /\ bx_n cld2_st = bx_n L0 /\
  bx_fl pro_inv = 200%nat /\ sk_lt 200 (skB pro_inv) (xbB pro_inv) = true.
Proof. vm_compute. repeat split. Qed.
End k.

Section s. Context {fx : FPState}.
Variable segs : list Segment.
Hypothesis Htbl : table_ok segs dtbl.
Hypothesis IMG : forall i, 0 <= i < 8 -> seg_rom segs (Z_to_bv 64 (RO_Z + i)) = Some (byte_of_word (Z_to_bv 64 KCONST) i).
Definition rod_m (ms : machine_state) : Prop :=
  forall i, 0 <= i < 8 -> mbyte segs (ms_mem ms) (RO_Z + i) = seg_rom segs (Z_to_bv 64 (RO_Z + i)).

Lemma ssm_ok : forall E ms, st_okF segs E (bss L0) ms -> rod_m ms -> st_okF segs E ssm ms.
Proof.
intros E ms (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) R.
pose proof L0_shape as (_ & P & Rv & _).
unfold st_okF, ssm. cbn [ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts].
split; [exact H1|]. split; [rewrite H2, P; reflexivity|]. split; [exact H3|]. split; [rewrite H4, Rv; reflexivity|].
split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. split.
- split; [vm_compute; reflexivity|]. split; [|cbn; tauto]. constructor; [|constructor].
  unfold region_ok, rcv. cbv zeta. cbn [base_val r_base r_lo r_hi r_wlo r_whi r_chunks]. split; [lia|]. split; [lia|].
  split; [intros o Ho; lia|]. constructor; [|constructor]. intros i Hi. cbn in Hi.
  exists (byte_of_word (Z_to_bv 64 KCONST) i). split; [reflexivity|].
  replace (0 + CA_z12_kconst + i) with (RO_Z + i) by (unfold RO_Z; lia). rewrite R by lia. apply IMG; lia.
- unfold facts_ok. cbn. tauto.
Qed.

Lemma mem_ok_same : forall E m m' rs, mem_ok segs E m rs -> (forall x, m' x = m x) -> mem_ok segs E m' rs.
Proof.
intros E m m' rs (Hwf & Hok & Hpw) Hx. split; [exact Hwf|]. split; [|exact Hpw].
eapply Forall_impl; [|exact Hok]. intros r Hr. unfold region_ok in *. destruct Hr as (R1 & R2 & R3 & R4).
split; [exact R1|]. split; [exact R2|]. split.
- intros o Ho. apply (writable_same segs m m'); [apply Hx|exact (R3 o Ho)].
- eapply Forall_impl; [|exact R4]. intros c Hc i Hi. destruct (Hc i Hi) as (b & Hb & Hm). exists b. split; [exact Hb|].
  rewrite (mbyte_same segs m m'); [exact Hm|apply Hx].
Qed.

(* carry a full extended state over a step that only changed registers/pc and left memory pointwise equal *)
Lemma stB_swap : forall E s s' ss2 ms ms', st_okB segs E s ms -> st_okF segs E ss2 ms' -> (forall x, ms_mem ms' x = ms_mem ms x) ->
  bss s' = mkSST (ss_pc ss2) (ss_regs ss2) (ss_fregs ss2) (ss_mem (bss s)) (ss_resv ss2) (ss_facts (bss s)) ->
  bxx s' = bxx s -> bx_d s' = bx_d s -> bx_w s' = bx_w s -> bx_n s' = bx_n s -> st_okB segs E s' ms'.
Proof.
intros E s s' ss2 ms ms' ((HF & HX) & HD & HW & HN) HF2 Hx Hs Hxx Hd Hw Hn.
pose proof HF as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
split; [split|].
- change (st_okF segs E (bss s') ms'). rewrite Hs. destruct HF2 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  unfold st_okF. cbn [ss_pc ss_regs ss_fregs ss_mem ss_resv ss_facts].
  do 7 (split; [assumption|]). split; [exact (mem_ok_same E _ _ _ B8 Hx)|exact B9].
- change (ext_ok segs E (ms_mem ms') (ss_mem (bss s')) (bxx s')). rewrite Hs, Hxx. cbn [ss_mem].
  exact (ext_frame segs E _ _ _ _ _ (mem_ok_wf segs E _ _ B8) HX (fun x _ => Hx x) eq_refl).
- split; [|split; [rewrite Hw; exact HW|rewrite Hn; exact HN]].
  change (Forall (xdata_ok segs E (ms_mem ms') (ss_mem (bss s')) (xs_rs (bxx s'))) (bx_d s')). rewrite Hs, Hxx, Hd. cbn [ss_mem].
  eapply Forall_impl; [|exact HD]. intros x (D1 & D2 & D3 & Db & Dr & Dx).
  split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [|split; assumption].
  intros a Ha. destruct (Db a Ha) as (b & Hb & Hm). exists b. split; [exact Hb|].
  rewrite (mbyte_same segs (ms_mem ms) (ms_mem ms') a (Hx _)). exact Hm.
Qed.

Theorem cld_step : forall E ms, st_okB segs E L0 ms -> rod_m ms ->
  exists ms', ms_svc_pending ms = None /\ RiscvSemantics.step segs ms = MachineOk ms' /\
    st_okB segs E cld2_st ms' /\ (forall x, ms_mem ms' x = ms_mem ms x).
Proof.
intros E ms HS R.
pose proof (proj1 (proj1 HS)) as HF. pose proof HF as (_ & _ & Hsv & _).
destruct (sym_stepF_sound segs dtbl Htbl E ssm ssm' ms (ssm_ok E ms HF R) (cld_eq segs)) as (ms' & Hst & HS' & Hfr).
assert (Hx : forall x, ms_mem ms' x = ms_mem ms x).
{ intros x. apply Hfr. intros (r & Hr & Ha). destruct Hr as [<-|[]]. cbn in Ha. lia. }
pose proof L0_shape as (_ & _ & _ & Hs & Hxx & Hd & Hw & Hn & _).
exists ms'. split; [exact Hsv|]. split; [exact Hst|]. split; [|exact Hx].
exact (stB_swap E L0 cld2_st ssm' ms ms' HS HS' Hx Hs Hxx Hd Hw Hn).
Qed.
End s.
