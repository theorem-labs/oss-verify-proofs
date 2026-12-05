(* SCRATCH (runs/zero12v-body, job zero12v-body / B142; PLAYBOOK rule 9: not a checked result).
   ZERO12V zero12v_decode_frame (0x94fc4, 321 instructions): cut states and engine runs of every segment, modelled on
   V210X VEng (header copied by script).  Cut points:
     ENTRY   0x94fc4 -> AV_LOG (dimension or short-packet reject) | FF_GET_BUFFER
     LOG_RET 0x950ac -> RET_PC 0x950ec          GB_RET 0x95104: a0 < 0 -> RET_PC ; a0 >= 0 -> GH (first row)
     GF  0x9521c full group (w - x >= 6, 16 packet bytes): direct plane writes -> GH (x + 6 < w) | LATCH
     GTk 0x9521c tail group (w - x in [1,5]) with exactly k complete packet words left (k = 0..3), or >= 4 (k = 4):
         writes into the stack temporaries -> MEMCPY (Y copy, ra 0x95158)
     YRET 0x95158 -> MEMCPY (U copy, ra 0x95180)      URET 0x95180 -> MEMCPY (V copy, ra 0x95194)
     LATCH 0x95194 -> GH (next row) | GOT_ST 0x954b0      GOT_ST -> RET_PC (backward jump to the shared epilogue)
   Branches inside a group are decided by SEEDED conditions (the exact branch terms the engine computes, taken from
   the all-branch exploration in ZEng0): each seed is a Z fact the covers' preparations must prove. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Text.avcodec Require part01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry ExtBBridge.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vBody.  (* pipe1: code/data sites by name (layer lint) *)
Import ListNotations.
Open Scope Z_scope.

Definition dtbl := part01.t_zero12v_decode_frame.
Definition ENTRY : Z := CA_decode_frame.
Definition MEMCPY : Z := CA_z12_memcpy.
Definition LOG_RET : Z := CA_z12_log_ret.
Definition GB_RET : Z := CA_z12_gb_ret.
Definition RET_PC : Z := CA_z12_ret.
Definition GH : Z := CA_z12_gh.
Definition LATCH : Z := CA_z12_latch.
Definition GOT_ST : Z := CA_z12_got_st.
Definition CLD : Z := CA_z12_cld.   (* ld a0, -468(a0): the image constant 0x34f60 (four 0x8000 halfwords) *)
Definition CLD2 : Z := CA_z12_cld2.
Definition YRET : Z := CA_z12_yret.
Definition URET : Z := CA_z12_uret.

Definition ent_regs : list sv := map (fun i => match i with 0 => SLit 0 | _ => SOff i 0 end)%nat (seq 0 32).
Definition ent_stack : region := mkRegion (Some 2%nat) (-176) 0 (-176) 0 [].
Definition ent_tag : region := mkRegion (Some 10%nat) 28 32 28 28 [mkChunk 28 (CVal 4 (SOff 204 0))].
Definition ent_avd : region := mkRegion (Some 10%nat) 112 120 112 112 [mkChunk 112 (CVal 4 (SOff 200 0)); mkChunk 116 (CVal 4 (SOff 201 0))].
Definition ent_pkt : region := mkRegion (Some 13%nat) 24 36 24 24 [mkChunk 24 (CVal 8 (SOff 202 0)); mkChunk 32 (CVal 4 (SOff 203 0))].
Definition ent_mem : list region := [ent_stack; ent_tag; ent_avd; ent_pkt].
Definition ent_facts : facts :=
  mkFacts [(200%nat, mkAF 0 (2 ^ 21) 0); (201%nat, mkAF 0 (2 ^ 21) 0); (203%nat, mkAF 0 (2 ^ 31 - 1) 0); (204%nat, mkAF 0 (2 ^ 32 - 1) 0)] [] [].
Definition ent_inv : bx := BX (SX (mkSST ENTRY ent_regs frs ent_mem None ent_facts) (XS [] [])) [] [] [] 210.

Definition post_regs : list sv := map (fun i => match i with 0 => SLit 0 | _ => SOff (rA i) 0 end)%nat (seq 0 32).
(* frame: 176 bytes, thirteen saved words at sp+72 .. sp+168 (s11, s10, ..., s1, s0, ra) as atoms 61 .. 73 *)
Definition stk176 : region :=
  mkRegion (Some (rA 2)) 0 176 0 72 (map (fun j => mkChunk (72 + 8 * Z.of_nat j) (CVal 8 (SOff (61 + j) 0))) (seq 0 13)).
Definition rs_inv : bx := BX (SX (mkSST LOG_RET post_regs frs [stk176] None (mkFacts [] [] [])) (XS [] [])) [] [] [] FL.
Definition rf_inv : bx :=
  BX (SX (mkSST GB_RET post_regs frs [stk176] None (mkFacts [] [mkAC BC_LT (SOff (rA 10) 0) (SLit 0)] [])) (XS [] [])) [] [] [] FL.

(* ---------- buffer success ---------- *)
Definition AY := 9%nat. Definition YEND := 10%nat. Definition AU := 11%nat. Definition UEND := 12%nat.
Definition AV := 13%nat. Definition VEND := 14%nat. Definition PKT := 15%nat. Definition PEND := 16%nat.
Definition aH := 81%nat. Definition aSZ := 89%nat.
Definition rconst : region := mkRegion None CA_z12_kconst CA_z12_kconst_end CA_z12_kconst CA_z12_kconst [mkChunk CA_z12_kconst (CImg 8)].
Definition pavd : region := mkRegion (Some (rA 8)) 112 120 112 112 [mkChunk 112 (CVal 4 (SOff (rA 9) 0)); mkChunk 116 (CVal 4 (SOff aH 0))].
Definition l_pic : region :=
  mkRegion (Some (rA 20)) 0 24 0 0 [mkChunk 0 (CVal 8 (SOff 82 0)); mkChunk 8 (CVal 8 (SOff 83 0)); mkChunk 16 (CVal 8 (SOff 84 0))].
Definition l_ls : region :=
  mkRegion (Some (rA 20)) 64 76 64 64 [mkChunk 64 (CVal 4 (SOff 85 0)); mkChunk 68 (CVal 4 (SOff 86 0)); mkChunk 72 (CVal 4 (SOff 87 0))].
Definition l_got : region := mkRegion (Some (rA 19)) 0 4 0 4 [].
Definition l_pks : region := mkRegion (Some (rA 18)) 24 36 24 24 [mkChunk 24 (CVal 8 (SOff PKT 0)); mkChunk 32 (CVal 4 (SOff aSZ 0))].
Definition planes : list xregion := [XR ([AY], 0) ([YEND], 0) []; XR ([AU], 0) ([UEND], 0) []; XR ([AV], 0) ([VEND], 0) []].
Definition pktx : list xdata := [XD ([PKT], 0) ([PEND], 0) 0 ([PKT], 0)].
Definition SPF : afact := mkAF 4096 (2 ^ 63) 0.
Definition BPF : afact := mkAF 0 (2 ^ 47) 0.
Definition pro_regs : list sv := map (fun i => match i with 0 => SLit 0 | 23 => SOff PKT 0 | _ => SOff (rA i) 0 end)%nat (seq 0 32).
Definition pro_inv : bx :=
  BX (SX (mkSST GB_RET pro_regs frs [stk176; pavd; l_pic; l_ls; l_got; l_pks] None
            (mkFacts (map (fun n => (n, PTR)) [AY; YEND; AU; UEND; AV; VEND; PKT; PEND; rA 19] ++
                      [(rA 2, SPF); (rA 8, BPF); (rA 18, BPF); (rA 20, BPF); (aH, mkAF 1 (2 ^ 21) 0); (rA 9, mkAF 2 (2 ^ 21) 0); (rA 24, mkAF 1 (2 ^ 31) 0)])
                     [mkAC BC_GE (SOff (rA 10) 0) (SLit 0)] []))
         (XS planes [])) pktx [] [] FL.

(* ---------- loop states ---------- *)
Definition aW := rA 9. Definition aST := rA 24.
Definition aL := 160%nat. Definition aS := 161%nat. Definition aE := 162%nat. Definition aX := 163%nat.
Definition aD := 164%nat. Definition aD2 := 165%nat. Definition aYp := 166%nat. Definition aUp := 167%nat. Definition aVp := 168%nat.
Definition mk_regs (ov : nat -> option sv) : list sv :=
  map (fun i => match i with 0 => SLit 0 | _ => match ov i with Some v => v | None => SOff (rA i) 0 end end)%nat (seq 0 32).
Definition ovl (l : list (nat * sv)) (i : nat) : option sv :=
  match find (fun p => Nat.eqb (fst p) i) l with Some (_, v) => Some v | None => None end.
Definition gh_ov : list (nat * sv) :=
  [(10%nat, SOff aYp 0); (11%nat, SOff aD 0); (12%nat, SOff aD2 0); (13%nat, SOff aUp 0); (14%nat, SOff aVp 0);
   (15%nat, SOff aYp 0); (18%nat, SLit (-2147450880)); (19%nat, SOff aX 0); (21%nat, SOff aVp 0); (22%nat, SOff aUp 0);
   (23%nat, SOff aS 0); (25%nat, SOff aL 0); (26%nat, SOff aE 0); (27%nat, SLit 4)].
Definition g_le : list (lin * lin) :=
  [(([AY], 0), ([aYp], 0)); (([aYp], 12), ([YEND], 0)); (([AU], 0), ([aUp], 0)); (([aUp], 6), ([UEND], 0));
   (([AV], 0), ([aVp], 0)); (([aVp], 6), ([VEND], 0)); (([PKT], 0), ([aS], 0)); (([aS], 16), ([PEND], 0))].
Definition stkL : region :=
  mkRegion (Some (rA 2)) 0 176 0 72
    ([mkChunk 0 (CVal 8 (SOff (rA 19) 0)); mkChunk 8 (CVal 8 (SOff (rA 18) 0)); mkChunk 16 (CVal 8 (SOff aW 1));
      mkChunk 24 (CVal 8 (SLit 9223512776490647552)); mkChunk 32 (CVal 8 (SAlu ALU_SLL (SOff aW 0) (SLit 1)))] ++
     map (fun j => mkChunk (72 + 8 * Z.of_nat j) (CVal 8 (SOff (61 + j) 0))) (seq 0 13)).
Definition g_facts : facts :=
  mkFacts (map (fun n => (n, PTR)) [AY; YEND; AU; UEND; AV; VEND; PKT; PEND; rA 19; aS; aE; aYp; aUp; aVp] ++
           [(rA 2, SPF); (rA 8, BPF); (rA 18, BPF); (rA 20, BPF); (aH, mkAF 1 (2 ^ 21) 0); (aW, mkAF 2 (2 ^ 21) 0);
            (aST, mkAF 1 (2 ^ 31) 0); (aL, mkAF 0 (2 ^ 21) 0); (aX, mkAF 0 (2 ^ 21) 0); (aD, mkAF 1 (2 ^ 21) 0);
            (aD2, mkAF 2 (2 ^ 22) 0)]) [] [].
Definition gh_gen : bx :=
  BX (SX (mkSST GH (mk_regs (ovl gh_ov)) frs [stkL; pavd; l_pic; l_ls; l_got; l_pks] None g_facts) (XS planes g_le)) pktx [] [] FL.

(* seeded branch terms (ZEng0): rem c = aE - aS + c, the packet bytes left after the group base moved by -c *)
Definition remT (c : Z) : sv :=
  if Z.eqb c 0 then SAlu ALU_ADD (SMd M_MUL (SOff aS 0) (SLit (-1))) (SOff aE 0)
  else SAlu ALU_ADD (SAlu ALU_ADD (SMd M_MUL (SOff aS 0) (SLit (-1))) (SLit c)) (SOff aE 0).
Definition modeT : sv := SAlu ALU_OR (SAlu ALU_SLT (SOff aD 0) (SLit 6)) (SAlu ALU_SLT (remT 0) (SLit 16)).
Definition fullT : sv := SAlu ALU_XOR (SAlu ALU_SLT (SOff aD 0) (SLit 6)) (SLit 1).
Definition gf_conds : list acond :=
  [mkAC BC_EQ modeT (SLit 0); mkAC BC_GE (remT 0) (SLit 4); mkAC BC_GE (remT (-4)) (SLit 4);
   mkAC BC_GE (remT (-8)) (SLit 4); mkAC BC_GE (remT (-12)) (SLit 4); mkAC BC_NE fullT (SLit 0)].
Definition gt_conds (k : nat) : list acond :=
  [mkAC BC_NE modeT (SLit 0); mkAC BC_EQ fullT (SLit 0)] ++
  map (fun j => mkAC BC_GE (remT (- 4 * Z.of_nat j)) (SLit 4)) (seq 0 k) ++
  (if Nat.ltb k 4 then [mkAC BC_LT (remT (- 4 * Z.of_nat k)) (SLit 4)] else []).
Definition base_atoms : list (nat * afact) :=
  map (fun n => (n, PTR)) [AY; YEND; AU; UEND; AV; VEND; PKT; PEND; rA 19; aS; aE; aYp; aUp; aVp] ++
  [(rA 2, SPF); (rA 8, BPF); (rA 18, BPF); (rA 20, BPF); (aH, mkAF 1 (2 ^ 21) 0); (aW, mkAF 2 (2 ^ 21) 0);
   (aST, mkAF 1 (2 ^ 31) 0); (aL, mkAF 0 (2 ^ 21) 0); (aX, mkAF 0 (2 ^ 21) 0); (aD, mkAF 1 (2 ^ 21) 0)].
Definition l_mem : list region := [stkL; pavd; l_pic; l_ls; l_got; l_pks].
Definition mk_st (pc : Z) (ov : list (nat * sv)) (cs : list acond) (le : list (lin * lin)) : bx :=
  BX (SX (mkSST pc (mk_regs (ovl ov)) frs l_mem None (mkFacts base_atoms cs [])) (XS planes le)) pktx [] [] FL.
Definition gf_st : bx := mk_st GH gh_ov gf_conds g_le.
Definition gt_le (k : nat) : list (lin * lin) := [(([PKT], 0), ([aS], 0)); (([aS], 4 * Z.of_nat k), ([PEND], 0))].
Definition gt_st (k : nat) : bx := mk_st GH gh_ov (gt_conds k) (gt_le k).
(* after a memcpy: the decoder's callee-saved registers; a0 = the copy's destination *)
Definition aN := 169%nat.
Definition ret_ov : list (nat * sv) :=
  [(18%nat, SLit (-2147450880)); (19%nat, SOff aX 0); (21%nat, SOff aVp 0); (22%nat, SOff aUp 0);
   (25%nat, SOff aL 0); (26%nat, SOff aE 0); (27%nat, SLit 4)].
Definition yret_st : bx := mk_st YRET ret_ov [] [].
Definition uret_st : bx := mk_st URET ((23%nat, SOff aN 0) :: ret_ov) [] [].
Definition latch_st : bx := mk_st LATCH [(18%nat, SLit (-2147450880)); (19%nat, SOff 170 0); (25%nat, SOff aL 0); (26%nat, SOff aE 0); (27%nat, SLit 4)] [] [].
Definition got_inv : bx := BX (SX (mkSST GOT_ST (mk_regs (ovl [(18%nat, SOff 170 0); (19%nat, SOff 171 0)])) frs l_mem None (mkFacts [] [] [])) (XS [] [])) [] [] [] FL.

(* the image load at CLD is not computed by the generic-segment runs (it reads the image); it is the single-instruction
   obligation cld_step (ZCld): from a leaf at CLD, one step gives cld_next of it. *)
Definition set_pcB (s : bx) (pc : Z) : bx :=
  let ss := bss s in
  BX (SX (mkSST pc (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss) (ss_facts ss)) (bxx s)) (bx_d s) (bx_w s) (bx_n s) (bx_fl s).
Definition KCONST : Z := 9223512776490647552.
Definition cld_next (L : bx) : bx := set_pcB (set_regB L 10 (SLit KCONST)) CLD2.
Definition cld2_st : bx := Eval vm_compute in match ExtBDef.exploreB nsegs dtbl 200 [CLD; GOT_ST] 4 pro_inv with Some (L :: _) => cld_next L | _ => pro_inv end.
Section leaves. Context {fx : FPState}.
Definition entLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [AV_LOG; FF_GET_BUFFER] 8 ent_inv with Some l => l | None => [] end.
Definition rsLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [RET_PC] 4 rs_inv with Some l => l | None => [] end.
Definition rfLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [RET_PC] 4 rf_inv with Some l => l | None => [] end.
Definition proLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [CLD; GOT_ST] 4 pro_inv with Some l => l | None => [] end.
Definition gfLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; LATCH; MEMCPY] 4 gf_st with Some l => l | None => [] end.
Definition gt0Leaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 0) with Some l => l | None => [] end.
Definition gt1Leaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 1) with Some l => l | None => [] end.
Definition gt2Leaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 2) with Some l => l | None => [] end.
Definition gt3Leaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 3) with Some l => l | None => [] end.
Definition gt4Leaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 4) with Some l => l | None => [] end.
Definition yretLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [MEMCPY] 4 yret_st with Some l => l | None => [] end.
Definition uretLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [MEMCPY] 4 uret_st with Some l => l | None => [] end.
Definition cld2Leaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH] 4 cld2_st with Some l => l | None => [] end.
Definition latchLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [GH; GOT_ST] 4 latch_st with Some l => l | None => [] end.
Definition epiLeaves : list bx := Eval vm_compute in match exploreB nsegs dtbl 200 [RET_PC] 4 got_inv with Some l => l | None => [] end.
End leaves.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma entE_eq : exploreB segs dtbl 200 [AV_LOG; FF_GET_BUFFER] 8 ent_inv = Some entLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma rsE_eq : exploreB segs dtbl 200 [RET_PC] 4 rs_inv = Some rsLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma rfE_eq : exploreB segs dtbl 200 [RET_PC] 4 rf_inv = Some rfLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma proE_eq : exploreB segs dtbl 200 [CLD; GOT_ST] 4 pro_inv = Some proLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma gfE_eq : exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 gf_st = Some gfLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma gt0E_eq : exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 0) = Some gt0Leaves. Proof. vm_compute. reflexivity. Qed.
Lemma gt1E_eq : exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 1) = Some gt1Leaves. Proof. vm_compute. reflexivity. Qed.
Lemma gt2E_eq : exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 2) = Some gt2Leaves. Proof. vm_compute. reflexivity. Qed.
Lemma gt3E_eq : exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 3) = Some gt3Leaves. Proof. vm_compute. reflexivity. Qed.
Lemma gt4E_eq : exploreB segs dtbl 200 [GH; LATCH; MEMCPY] 4 (gt_st 4) = Some gt4Leaves. Proof. vm_compute. reflexivity. Qed.
Lemma yretE_eq : exploreB segs dtbl 200 [MEMCPY] 4 yret_st = Some yretLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma uretE_eq : exploreB segs dtbl 200 [MEMCPY] 4 uret_st = Some uretLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma cld2E_eq : exploreB segs dtbl 200 [GH] 4 cld2_st = Some cld2Leaves. Proof. vm_compute. reflexivity. Qed.
Lemma latchE_eq : exploreB segs dtbl 200 [GH; GOT_ST] 4 latch_st = Some latchLeaves. Proof. vm_compute. reflexivity. Qed.
Lemma epiE_eq : exploreB segs dtbl 200 [RET_PC] 4 got_inv = Some epiLeaves. Proof. vm_compute. reflexivity. Qed.
End eqs.
(* the leaf pcs of every run *)
Section pcs. Context {fx : FPState}.
Lemma ent_pcs : map (fun L => ss_pc (bss L)) entLeaves = [AV_LOG; AV_LOG; FF_GET_BUFFER; AV_LOG; FF_GET_BUFFER; AV_LOG; FF_GET_BUFFER; AV_LOG; FF_GET_BUFFER; AV_LOG]. Proof. vm_compute. reflexivity. Qed.
Lemma rs_pcs : map (fun L => ss_pc (bss L)) rsLeaves = [RET_PC]. Proof. vm_compute. reflexivity. Qed.
Lemma rf_pcs : map (fun L => ss_pc (bss L)) rfLeaves = [RET_PC]. Proof. vm_compute. reflexivity. Qed.
Lemma pro_pcs : map (fun L => ss_pc (bss L)) proLeaves = [CLD]. Proof. vm_compute. reflexivity. Qed.
Lemma cld2_pcs : map (fun L => ss_pc (bss L)) cld2Leaves = [GH]. Proof. vm_compute. reflexivity. Qed.
Lemma gf_pcs : map (fun L => ss_pc (bss L)) gfLeaves = [GH; LATCH]. Proof. vm_compute. reflexivity. Qed.
Lemma gt0_pcs : map (fun L => ss_pc (bss L)) gt0Leaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma gt1_pcs : map (fun L => ss_pc (bss L)) gt1Leaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma gt2_pcs : map (fun L => ss_pc (bss L)) gt2Leaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma gt3_pcs : map (fun L => ss_pc (bss L)) gt3Leaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma gt4_pcs : map (fun L => ss_pc (bss L)) gt4Leaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma yret_pcs : map (fun L => ss_pc (bss L)) yretLeaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma uret_pcs : map (fun L => ss_pc (bss L)) uretLeaves = [MEMCPY]. Proof. vm_compute. reflexivity. Qed.
Lemma latch_pcs : map (fun L => ss_pc (bss L)) latchLeaves = [GOT_ST; GH]. Proof. vm_compute. reflexivity. Qed.
Lemma epi_pcs : map (fun L => ss_pc (bss L)) epiLeaves = [RET_PC]. Proof. vm_compute. reflexivity. Qed.
(* return addresses at the call leaves (x1) *)
Lemma gt_ra : forall l, In l [gt0Leaves; gt1Leaves; gt2Leaves; gt3Leaves; gt4Leaves] ->
  map (fun L => nth 1 (ss_regs (bss L)) (SLit 0)) l = [SLit YRET].
Proof. intros l H. repeat (destruct H as [<-|H]; [vm_compute; reflexivity|]). destruct H. Qed.
Lemma yret_ra : map (fun L => nth 1 (ss_regs (bss L)) (SLit 0)) yretLeaves = [SLit URET]. Proof. vm_compute. reflexivity. Qed.
Lemma uret_ra : map (fun L => nth 1 (ss_regs (bss L)) (SLit 0)) uretLeaves = [SLit LATCH]. Proof. vm_compute. reflexivity. Qed.
End pcs.
