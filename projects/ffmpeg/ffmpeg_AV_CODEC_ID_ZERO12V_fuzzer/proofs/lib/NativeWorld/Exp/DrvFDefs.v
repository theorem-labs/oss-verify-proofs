From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvBDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvFRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation Mg := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.Mg native_image_ctx) (only parsing).
Local Notation driveV_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVDefs.driveV_ok native_image_ctx) (only parsing).
Local Notation lin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0n.lin native_image_ctx) (only parsing).
(* DrvFDefs: the frame layer's checker driveF_ok (computation only; soundness in DrvFSound, the return leaf in DrvFRet).
   driveF_ok = DrvVDefs.driveV_ok, unchanged, && certF_ok && the live-count check of DrvBDefs (certB_live <= Mg), the
   DrvB pattern.  certF_ok KA: every goto's renaming keeps the atoms below KA (the callee's entry registers), and every
   join target's k is at least KA.
   retF: the return leaf.  The callee's return pcs are in driveV_ok's extra stop list xs; at the leaf the pc is one of
   them and holds jalr x0, 0(ra) (ret_at, by the code table), ra, sp and the callee-saved registers (and the
   callee-saved FP registers) are the entry pattern's (R0, F0), whose atoms lie below KA, resv is None, and the ghost
   heap has at most gmax entries. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvVDefs DrvBDefs DrvFRel.
Import ListNotations.
Open Scope Z_scope.

Fixpoint certF_ok (KA : nat) (c : certU) : bool :=
match c with
| CULeaf => true
| CUBranch t f | CUSplit0 t f => certF_ok KA t && certF_ok KA f
| CUPm s | CUReallocNull s | CUFree s | CUFreeNull s | CUMemset s | CUMemcpy s | CUMemcpy0 s => certF_ok KA s
| CUJoin _ kJ _ s r => Nat.leb KA kJ && certF_ok KA s && certF_ok KA r
| CULoop _ _ b => certF_ok KA b
| CUGoto _ s => ren_lo KA s
| CUScan _ cs => forallb (certF_ok KA) cs
end.

Section d. Context {fx : FPState}.
Definition driveF_ok (lin : bool) (leaf_chk : nat -> list (nat * sv) -> sstate -> bool) (thr thrc N : Z) (xs : list Z)
  (d KA Mg : nat) (ts : list targetU) (c : certU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
driveV_ok lin leaf_chk thr thrc N xs d ts c ss0 k gs && certF_ok KA c && Nat.leb (certB_live (length gs) c) Mg.
End d.

(* ---------- the return leaf ---------- *)
Definition RSAVED : list Z := [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27].
Definition FSAVED : list Z := [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27].
Definition RET_W : Z := 0x00008067.
Definition ret_at (pc : Z) : bool := match clookup ztbl pc with Some w => Z.eqb w RET_W | None => false end.
Definition retF (KA : nat) (rets : list Z) (R0 F0 : list sv) (gmax : nat) (k : nat) (gs : list (nat * sv)) (ss : sstate) : bool :=
existsb (Z.eqb (ss_pc ss)) rets && ret_at (ss_pc ss) &&
match ss_resv ss with None => true | Some _ => false end && Nat.leb (length gs) gmax &&
forallb (fun r => sv_eqb (sr_get (ss_regs ss) (Z_to_bv 5 r)) (sr_get R0 (Z_to_bv 5 r)) && sv_atoms_lt KA (sr_get R0 (Z_to_bv 5 r)))
  RSAVED &&
forallb (fun r => sv_eqb (sfr_get (ss_fregs ss) (Z_to_bv 5 r)) (sfr_get F0 (Z_to_bv 5 r)) && sv_atoms_lt KA (sfr_get F0 (Z_to_bv 5 r)))
  FSAVED.

(* the entry's write ranges: the frame [sp - STK, sp) (atom 0), the entry ghost blocks, DKEEP and errno *)
Definition ent_region_ok (STK : Z) (gb : list (nat * Z)) (r : YP09.region) : bool :=
(r_whi r <=? r_wlo r) ||
match r_base r with
| Some O => (- STK <=? r_wlo r) && (r_whi r <=? 0)
| Some n => match blk_size gb n with Some sz => (0 <=? r_wlo r) && (r_whi r <=? sz) | None => false end
| None => sub_ivl DKEEP (r_wlo r) (r_whi r) || sub_ivl [(errno_addr B, errno_addr B + 4)] (r_wlo r) (r_whi r)
end.
Definition entry_wr_okb (STK : Z) (gb : list (nat * Z)) (rs : smem) : bool := forallb (ent_region_ok STK gb) rs.

End NativeWorldImage.
