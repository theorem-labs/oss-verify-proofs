(* Experiment 6 (harness-structures): the whole loop nest of decode_frame (row head 0x94f70 to the ret at
   0x9502c) on the real ZERO12V image.  This file: the symbolic states (data) and the engine runs.

   Atoms (one numbering for every state):
     1..8    column-loop moving atoms (V, S, U, Y, T, N, s6, s7), as in exp4
     9..16   plane/packet extent bounds AY YEND AU UEND AV VEND PKT PEND (parameters)
     20 + i  register x_i at the row head (20..51); at the column head the same atoms are parameters, except
             x18..x23 and x31 which hold the column atoms
     60      avpkt->size;  61..69  the words saved in the stack frame (s7, s6, ..., s0, ra)
     80, 81  avctx->width, avctx->height;  82..84 pic->data[0..2];  85..87 pic->linesize[0..2]
   Frame regions (in every state): the stack frame [sp, sp+80) (read only, saved words), avpkt->size (read only),
   the got_frame cell (writable, 4 bytes).  Extents: the three planes (writable, contents free) and the packet
   (data extent, contents free: input list 0). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Text.avcodec Require part01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBHint ExtBNe.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Export EngBase.
Import ListNotations.
Open Scope Z_scope.

Definition ntbl := part01.t_zero12v_decode_frame.
Definition ROW_HEAD : Z := 0x94f70.
Definition COL_HEAD : Z := 0x94f90.
Definition COL_EXIT : Z := 0x94ff4.
Definition ROW_EXIT : Z := 0x94ff8.
Definition RET_PC : Z := 0x9502c.

Definition aV := 1%nat. Definition aS := 2%nat. Definition aU := 3%nat. Definition aY := 4%nat.
Definition aT := 5%nat. Definition aN := 6%nat.
Definition AY := 9%nat. Definition YEND := 10%nat. Definition AU := 11%nat. Definition UEND := 12%nat.
Definition AV := 13%nat. Definition VEND := 14%nat. Definition PKT := 15%nat. Definition PEND := 16%nat.
Definition aSZ := 60%nat.


(* frame regions *)
Definition stack_region : region :=
  mkRegion (Some (rA 2)) 8 80 0 0
    (map (fun j => mkChunk (8 * Z.of_nat j) (CVal 8 (SOff (61 + (j - 1)) 0))) (seq 1 9)).
Definition pkt_region : region := mkRegion (Some (rA 8)) 32 36 32 32 [mkChunk 32 (CVal 4 (SOff aSZ 0))].
Definition got_region : region := mkRegion (Some (rA 9)) 0 4 0 4 [].
Definition avctx_region : region :=
  mkRegion (Some (rA 21)) 112 120 112 112 [mkChunk 112 (CVal 4 (SOff 80 0)); mkChunk 116 (CVal 4 (SOff 81 0))].
Definition pic_region : region :=
  mkRegion (Some (rA 20)) 0 24 0 0
    [mkChunk 0 (CVal 8 (SOff 82 0)); mkChunk 8 (CVal 8 (SOff 83 0)); mkChunk 16 (CVal 8 (SOff 84 0))].
Definition pic_ls_region : region :=
  mkRegion (Some (rA 20)) 64 76 64 64
    [mkChunk 64 (CVal 4 (SOff 85 0)); mkChunk 68 (CVal 4 (SOff 86 0)); mkChunk 72 (CVal 4 (SOff 87 0))].
(* avctx (width, height) and pic (data[0..2], linesize[0..2]) are read only in the prologue; they are carried as
   read-only frame regions so that every cut point has the same region list. *)
Definition frame_mem : list region := [stack_region; pkt_region; got_region; avctx_region; pic_region; pic_ls_region].

Definition planes : list xregion := [XR ([AY], 0) ([YEND], 0) []; XR ([AU], 0) ([UEND], 0) []; XR ([AV], 0) ([VEND], 0) []].
Definition pktx : list xdata := [XD ([PKT], 0) ([PEND], 0) 0 ([PKT], 0)].

Definition param_facts : list (nat * afact) :=
  map (fun n => (n, PTR)) [AY; YEND; AU; UEND; AV; VEND; PKT; PEND; rA 8; rA 9]
  ++ [(rA 2, mkAF 4096 (2 ^ 63) 0); (aSZ, mkAF 0 (2 ^ 31 - 1) 0)].

(* ---------- the row head ---------- *)
(* s2..s7 are scratch at the row head and the exit (the column loop reuses them): atoms 90..95, so that the
   pic/avctx bases rA 20, rA 21 stay fixed parameters *)
Definition row_regs : list sv :=
  map (fun i => match i with 0 => SLit 0 | 18 | 19 | 20 | 21 | 22 | 23 => SOff (72 + i) 0 | _ => SOff (rA i) 0 end)%nat
      (seq 0 32).
Definition row_inv : bx :=
  BX (SX (mkSST ROW_HEAD row_regs frs frame_mem None (mkFacts param_facts [] [])) (XS planes [])) pktx [] [] FL.

(* ---------- the column head ---------- *)
Definition col_regs : list sv :=
  map (fun i => match i with
                | 0 => SLit 0
                | 18 => SOff aV 0 | 19 => SOff aS 0 | 20 => SOff aU 0 | 21 => SOff aY 0
                | 22 => SOff 7 0 | 23 => SOff 8 0 | 31 => SOff aT 0
                | _ => SOff (rA i) 0 end)%nat (seq 0 32).
Definition col_params : list nat := [AY; YEND; AU; UEND; AV; VEND; PKT; PEND; aSZ] ++ map rA (seq 1 31) ++ seq 61 9 ++ seq 80 8 ++ seq 100 32.
Definition N4 : list nat := [aN; aN; aN; aN].
Definition col_le : list (lin * lin) :=
  [ (([AY], 0), ([aY], -2)); ((aY :: N4, -2), ([YEND], 0));
    (([aT], 0), (aY :: N4, 0)); ((aY :: N4, 0), ([aT], 0));
    (([AU], 0), ([aU], 0)); (([aU; aN; aN], 0), ([UEND], 0));
    (([AV], 0), ([aV], 0)); (([aV; aN; aN], 0), ([VEND], 0));
    (([PKT], 0), ([aS], -4)); ((aS :: N4 ++ N4, -4), ([PEND], 0)) ].
Definition col_inv : bx :=
  BX (SX (mkSST COL_HEAD col_regs frs frame_mem None
            (mkFacts ([(aT, PTR); (aN, mkAF 1 (2 ^ 23) 0)] ++ param_facts) [] []))
         (XS planes col_le)) pktx [] [] FL.
Definition hintN : ren := [(aN, SOff aN (-1))].
Definition col_spec : loopspecB := LSB col_inv (BMl ([aT], 0) ([aY], 0)) col_params 4 200 [COL_EXIT].

(* ---------- the exit (0x94ff8) ---------- *)
Definition exit_inv : bx :=
  BX (SX (mkSST ROW_EXIT row_regs frs frame_mem None (mkFacts param_facts [] [])) (XS planes [])) pktx [] [] FL.

Section run. Context {fx : FPState}.
Definition rowE := exploreB nsegs ntbl 200 [COL_HEAD; ROW_HEAD; ROW_EXIT] 4 row_inv.
Definition colE := loop_check_bhn nsegs ntbl hintN aN 4 col_spec.
Definition latchE (L : bx) := exploreB nsegs ntbl 200 [ROW_HEAD; ROW_EXIT] 4 L.
Definition epiE := exploreB nsegs ntbl 200 [RET_PC] 4 exit_inv.
Definition show1 (L : bx) := (ss_pc (bss L), f_conds (ss_facts (bss L)), ss_regs (bss L)).
End run.
