(* SCRATCH (runs/zero12v-body, job zero12v-body link 3 / B142; rule 9).  ZERO12V: helpers of the latch step
   (LATCH -> next row GH | GOT_ST): the row-product arithmetic (mul = mulw when Li * (L+1) < 2^31), soundness of
   dropX, and the concrete facts of the latch run.  geo2 is the row-product bound that geo lacks; ZSpec.GBok_z
   supplies it (gl_i * (ht - 1) < 2^31). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZArithZ ZBr ZEng ZCov ZInv ZPrep ZStep.
Import ListNotations.
Open Scope Z_scope.

Definition geo2 (E : env) : Prop :=
  0 <= u E 85 * (u E aH - 1) < 2 ^ 31 /\ 0 <= u E 86 * (u E aH - 1) < 2 ^ 31 /\ 0 <= u E 87 * (u E aH - 1) < 2 ^ 31.
Lemma geo2_base : forall E E', (forall n, In n base_ps -> u E' n = u E n) -> geo2 E -> geo2 E'.
Proof. intros E E' B G. unfold geo2 in *. rewrite !B by (vm_compute; tauto). exact G. Qed.

Lemma zc_id : forall z, 0 <= z < 2 ^ 64 -> zcanon z = z.
Proof. intros z H. unfold zcanon, M64. apply Z.mod_small. exact H. Qed.
Lemma row_z : forall b p l, 0 <= b < 2 ^ 47 -> 0 <= p < 2 ^ 31 -> 0 <= l -> l + 1 < 2 ^ 31 -> p * (l + 1) < 2 ^ 31 ->
  zalu64 ALU_ADD (zcanon (b + 0)) (zmd64 M_MUL (zext_low true 32 (zcanon (p + 0))) (zcanon (l + 1))) = b + p * (l + 1) /\
  zalu64 ALU_ADD (zcanon (b + 0)) (zmd32 M_MUL (zext_low true 32 (zcanon (p + 0))) (zcanon (l + 1))) = b + p * (l + 1).
Proof.
intros b p l Hb Hp Hl Hl1 Hpl.
assert (P0 : 0 <= p * (l + 1)) by (apply Z.mul_nonneg_nonneg; lia).
rewrite !Z.add_0_r, (zc_id b) by lia. rewrite (zc_id p) by lia. rewrite (zc_id (l + 1)) by lia.
assert (EX : zext_low true 32 p = p).
{ unfold zext_low. rewrite (zc_id p) by lia. change (2 ^ Z.of_N 32) with (2 ^ 32). rewrite (Z.mod_small p (2 ^ 32)) by lia.
  rewrite swrap32_small by lia. apply zc_id; lia. }
rewrite EX. unfold zalu64, zmd64, zmd32, zu32, M32. cbn [zalu_raw zmd_raw].
rewrite (zc_id b), (zc_id p), (zc_id (l + 1)) by lia.
rewrite (Z.mod_small p (2 ^ 32)) by lia. rewrite (Z.mod_small (l + 1) (2 ^ 32)) by lia.
rewrite swrap32_small by lia. rewrite !(zc_id (p * (l + 1))) by lia.
split; apply zc_id; lia.
Qed.

Section d. Context {fx : FPState}.
Variable segs : list Segment.
Lemma dropX_ok : forall E L ms, st_okB segs E L ms -> st_okB segs E (dropX L) ms.
Proof.
intros E [[ss X] d w n fl] ms ((HF & Hle & _) & _). unfold dropX, bss, bxx. cbn [bx_e sx_ss sx_x bx_fl xs_le].
split; [split; [exact HF|]|]; cbn [sx_x xs_le xs_rs].
- split; [exact Hle|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
- split; [constructor|]. split; constructor.
Qed.
End d.

(* ---------- the latch run ---------- *)
Definition lG : bx := nth 0 latchLeaves pro_inv.     (* GOT_ST: aL + 1 >= h *)
Definition lR : bx := nth 1 latchLeaves pro_inv.     (* GH: next row *)
Definition nrC : acond := mkAC BC_LT (SOff aL 1) (SOff aH 0).
Definition ndC : acond := mkAC BC_GE (SOff aL 1) (SOff aH 0).
Definition tY : sv := SAlu ALU_ADD (SOff 82 0) (SMdw M_MUL (SExt true 32 (SOff 85 0)) (SOff aL 1)).
Definition tU : sv := SAlu ALU_ADD (SOff 83 0) (SMd M_MUL (SExt true 32 (SOff 86 0)) (SOff aL 1)).
Definition tV : sv := SAlu ALU_ADD (SOff 84 0) (SMd M_MUL (SExt true 32 (SOff 87 0)) (SOff aL 1)).
Definition tY' : sv := SAlu ALU_ADD (SOff 82 0) (SMd M_MUL (SExt true 32 (SOff 85 0)) (SOff aL 1)).
Definition tV' : sv := SAlu ALU_ADD (SOff 84 0) (SMdw M_MUL (SExt true 32 (SOff 87 0)) (SOff aL 1)).
Definition tU' : sv := SAlu ALU_ADD (SOff 83 0) (SMdw M_MUL (SExt true 32 (SOff 86 0)) (SOff aL 1)).
Definition tE : sv := SAlu ALU_ADD (SOff aST 0) (SOff aE 0).
Definition r1 (L : bx) : bx := set_regB L 10 (SOff KY 0).
Definition r2 (L : bx) : bx := set_regB (r1 L) 15 (SOff KY 0).
Definition r3 (L : bx) : bx := set_regB (r2 L) 13 (SOff KU 0).
Definition r4 (L : bx) : bx := set_regB (r3 L) 22 (SOff KU 0).
Definition r5 (L : bx) : bx := set_regB (r4 L) 14 (SOff KV 0).
Definition r6 (L : bx) : bx := set_regB (r5 L) 21 (SOff KV 0).
Definition mvR : list (nat * sv) :=
  [(aL, SOff aL 1); (aS, SOff aE 0); (aE, SOff KE 0); (aX, SLit 0); (aD, SOff aW 0);
   (aD2, SAlu ALU_SLL (SOff aW 0) (SLit 1)); (aYp, SOff KY 0); (aUp, SOff KU 0); (aVp, SOff KV 0)].
Definition rtgt (E : env) : bx := if 6 <=? u E aW then gf_st else gt_st (kof (u E aST)).
Definition QR (T L : bx) : bx := if Z.eqb (ss_pc (bss L)) GH then T else got_inv.
Definition prepR (T L : bx) : bx := if Z.eqb (ss_pc (bss L)) GH then addQ (rowA ++ latA) T (rowl L) else dropX L.

Section f. Context {fx : FPState}.
Lemma latch_shape : latchLeaves = [lG; lR] /\ ss_pc (bss lG) = GOT_ST /\ ss_pc (bss lR) = GH /\
  has_cond lG ndC = true /\ has_cond lR nrC = true /\
  rowl lR = set_regB (r6 lR) 26 (SOff KE 0) /\
  nth 10 (ss_regs (bss lR)) (SLit 0) = tY /\ nth 15 (ss_regs (bss (r1 lR))) (SLit 0) = tY' /\
  nth 13 (ss_regs (bss (r2 lR))) (SLit 0) = tU /\ nth 22 (ss_regs (bss (r3 lR))) (SLit 0) = tU' /\
  nth 14 (ss_regs (bss (r4 lR))) (SLit 0) = tV /\ nth 21 (ss_regs (bss (r5 lR))) (SLit 0) = tV' /\
  nth 26 (ss_regs (bss (r6 lR))) (SLit 0) = tE /\
  ss_atoms_ltF 400 (bss lR) = true /\ mem_atoms_lt 400 (ss_mem (bss lR)) = true /\ b_atoms_lt 400 lR = true /\
  bx_w lR = [] /\ bx_n lR = [] /\
  bx_fl latch_st = 200%nat /\ sk_lt 200 (skB latch_st) (xbB latch_st) = true.
Proof. vm_compute. repeat split. Qed.
Lemma latch_tgt : forall T, In T tgts ->
  nob (ren_of base_ps [] T (rowl lR)) = true /\ rchk (ren_of base_ps [] T (rowl lR)) mvR = true /\
  forallb (fun L => bcovers base_ps (ren_of base_ps [] (QR T L) (prepR T L)) (QR T L) (prepR T L) &&
    forallb (fun n => Nat.ltb n 200) base_ps) latchLeaves = true.
Proof. intros T H. unfold tgts in H. cbn [map In] in H. repeat destruct H as [<-|H]; try contradiction; vm_compute; repeat split. Qed.
End f.
