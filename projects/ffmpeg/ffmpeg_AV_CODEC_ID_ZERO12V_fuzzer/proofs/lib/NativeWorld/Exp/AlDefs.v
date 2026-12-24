From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
(* The symbolic state aligned_alloc(16, n) is in when malloc returns p: the free proof's description of p's slot
   (YN0b), the slot's tail as set_size writes it, aligned_alloc's own frame, and n tied to the slot. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YM05 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
Import ListNotations.
Open Scope Z_scope.
Definition AL_RET : Z := CA_export_aligned_alloc_pa0.   (* in aligned_alloc, after the call of __libc_malloc_impl *)
Definition AL_END : Z := CA_export_aligned_alloc_p7c.   (* aligned_alloc's ret *)
Definition aN := 9%nat.              (* s1 holds n *)
Definition aRA0 := 64%nat. Definition aS00 := 65%nat. Definition aS10 := 66%nat.
Definition regs_al : list sv := SLit 0 :: map (fun i => if Nat.eqb i 8 then SLit 16 else SOff i 0) (seq 1 31).
Definition n_alias (r : rcase) : list (sv * sv) :=
  match r with
  | R0 => [(SAlu ALU_ADD (SOff aP 0) (SOff aN 0), SOff aEND 0)]
  | R5 => [(SAlu ALU_ADD (SOff aP 0) (SOff aN 0), SOff aEND (-5))]
  | R14 | R6 => [(SAlu ALU_ADD (SOff aP 0) (SOff aN 0), SOff aPN 0); (SAlu ALU_SUB (SOff aEND 0) (SOff aPN 0), SOff aRSV 0)]
  end.
Definition end_alias (k : kcase) : list (sv * sv) :=
  match k with
  | K1 | K2 => [(SAlu ALU_ADD (SOff aMEM 16) (SMd M_MUL STR16 (SOff aIDX 1)), SOff aEND 4)]
  | K3a | K3b => [(SAlu ALU_ADD (SOff aMEM 16) (SMd M_MUL (SOff aMP (-16)) (SOff aIDX 1)), SOff aEND 4)]
  end.
Definition rsv_bound (r : rcase) : list (nat * afact) :=
  match r with R6 => [(aRSV, mkAF 6 (2 ^ 20) 0)] | _ => [] end.
(* the header byte as set_size writes it back: (reserved code << 5) | idx, which is what it was *)
Definition hdr_alias (r : rcase) : list (sv * sv) :=
  match r with
  | R0 => [(SAlu ALU_OR (SLit 0) (SOff aIDX 0), SOff aH3 0)]
  | R14 => [(SAlu ALU_OR (SAlu ALU_SLL (SOff aRSV 0) (SLit 5)) (SOff aIDX 0), SOff aH3 0)]
  | R5 | R6 => [(SAlu ALU_OR (SLit 160) (SOff aIDX 0), SOff aH3 0)]
  end.
Definition al_facts (k : kcase) (r : rcase) : facts :=
  let G := free_facts k r in mkFacts (rsv_bound r ++ f_atoms G) (f_conds G) (f_alias G ++ end_alias k ++ n_alias r ++ hdr_alias r).
Definition reg_frame : region :=
  mkRegion (Some aSP) 0 32 0 0 [mkChunk 8 (CVal 8 (SOff aS10 0)); mkChunk 16 (CVal 8 (SOff aS00 0)); mkChunk 24 (CVal 8 (SOff aRA0 0))].
Definition reg_end1w : region := mkRegion (Some aEND) 0 1 0 0 [mkChunk 0 (CVal 1 (SLit 0))].
Definition reg_pnw : region := mkRegion (Some aPN) 0 1 0 1 [mkChunk 0 (CVal 1 (SLit 0))].
Definition reg_end5w : region :=
  mkRegion (Some aEND) (-5) 1 (-5) 0 [mkChunk (-5) (CVal 1 (SLit 0)); mkChunk (-4) (CVal 4 (SOff aRSV 0)); mkChunk 0 (CVal 1 (SLit 0))].
Definition reg_end5w5 : region :=
  mkRegion (Some aEND) (-5) 1 (-5) 0 [mkChunk (-5) (CVal 1 (SLit 0)); mkChunk (-4) (CVal 4 (SLit 5)); mkChunk 0 (CVal 1 (SLit 0))].
Definition w_end (r : rcase) : smem :=
  match r with
  | R0 => [reg_end1w]
  | R14 => [reg_end1w; reg_pnw]
  | R5 => [reg_end5w5]
  | R6 => [reg_end5w; reg_pnw]
  end.
Definition al_common : smem := [reg_hdr; reg_grp; reg_meta; reg_area; reg_ctx; reg_nl].
Definition al_rest (k : kcase) (r : rcase) : smem := al_common ++ k_mem k ++ w_end r.
Definition al_mem (k : kcase) (r : rcase) : smem := reg_frame :: al_rest k r.
Definition ss_al0 (k : kcase) (r : rcase) : sstate := mkSS AL_RET regs_al (al_rest k r) None (al_facts k r).
Definition ss_al (k : kcase) (r : rcase) : sstate := mkSS AL_RET regs_al (al_mem k r) None (al_facts k r).
Definition run_al k r := sym_run_toB src0segs src0tbl 2000 AL_END (ss_al k r).

End NativeWorldImage.
