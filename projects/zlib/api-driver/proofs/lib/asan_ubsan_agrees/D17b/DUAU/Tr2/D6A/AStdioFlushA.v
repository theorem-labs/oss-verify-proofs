(*                      (                     M3, helper of           (the             via                   ;                        ); api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/D6A/AStdioFlushA.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-HEX 0xffffffff is the all-ones 32-bit mask (a value; addr-audit skips all-f literals); word sweep of their d_ words on both ELFs (                    , the 4 M3 texts together): 1 RELOC, 2 BSS, 0 DIFFERENT. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (         ,           ,                 ):                (         ) with the AddrA qualifier; AUTO AddrAU.f___stdio_write (line 44). Code offsets are kept because             marks the function equal (api-driver.asan vs 17b); data values by the       lemma / definition they meet (Stdio_kit.ashsafe_cons_high, AsanW/F_syscalls got_ssp / ssp_guard). Relabel otherwise: the statements are the 11-15 ones with r2 values. *)
(* reloc14 e0ea39172961280dc6d8cf7dd7540f10 *)
(*         (B7 AFPR,           , DEV): AsanW/F_printf_iface.stdio_write_flush_stmt proved on the set-16 dsl ASan image:
   vfprintf's f->write(f, 0, 0) on stderr while stderr lends vfprintf's 80-byte internal buffer (SINK_stderr B):
   __stdio_write (AddrAU.f___stdio_write) writes the buffered bytes, Spec/Stdio.stdio_write 2 buf [], and leaves the FILE at the empty
   buffer.                                        with fd 2 and no source; the twin of U's                   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_stdio_write. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow SysStepF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

(** stdio_write_flush_stmt without its rng0 premise (the flush writes no source, so no zero-length range is read) *)
Lemma stdio_write_flush_coreA : forall (St : Type) (B : Z) RNG
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (buf : list Z) (st : St) (lo : Z) (canary : word),
    SINK_stderr B m (buf, st) ->
    a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 0 ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
    (bv_unsigned sp < 2^47) -> (B + 80 <= lo \/ bv_unsigned sp <= B) ->
    ssp_cells m canary -> mem_inv asegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG B 80 ->
    implAM RNG (stdio_write 2 buf [] : M St unit) st
          (stdio_write_flush_post B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrAU.f___stdio_write) fc None m (seg_rom asegs)).
Proof.
  intros until canary. intros SINK -> -> -> ST LO GLO SPHI SEPB SSP MI RSTK RIMG RB.
  destruct SINK as (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BGLO). cbn [fst] in FC, BUF, LEN.
  unfold OUT_DEPTH, GLOBALS_TOP in *.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LR : 0 <= zlength rest) by (unfold zlength; lia).
  pose proof (rw_cells_bytes_at _ _ _ _ BUF) as BY. cbn [cells_bytes cbytes] in BY. rewrite app_nil_r in BY.
  apply bytes_at_app in BY as [BY _].
  eapply implAM_mono.
  { eapply (stdio_write_spec_e (St:=St)) with (B := B) (fd := 2) (Fp := RSTDERR) (buf := buf) (s := []) (S := 0)
      (lo := lo) (canary := canary) (wend := B + 80) (bufsize := 80) (mode := mode) (lbf := 0xffffffff) (tail := tail)
      (flags := flags) (wfn := F_STDIO_WRITE).
    all: first [ exact FC | exact BY | exact ST | exact SSP | exact MI | exact RSTK | exact RIMG | reflexivity
               | (apply bytes_at_nil; unfold zlength; cbn [length]; lia)
               | (left; reflexivity)
               | (right; split; lia)
               | (eapply rng_sub; [exact RIMG| lia| lia])
               | (eapply rng_sub; [exact RB| lia| lia])
               | (unfold GLOBALS_TOP, STDIO_WRITE_DEPTH, got_ssp, ssp_guard, zlength in *; cbn [length] in *; lia)
               | match goal with |- ?g => idtac "FLUSH-OPEN:" g; fail 1 end ]. }
  cbv beta. intros [] st' ms' PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI'
                  & ST' & FC' & SSP' & ->).
  unfold STDIO_WRITE_DEPTH in MU.
  unfold stdio_write_flush_post. do 16 eexists. split; [reflexivity|].
  split. { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|]. split; [| exact SSP'].
  (* SINK_stderr B m' ([], st') *)
  exists flags, mode, tail, (zb buf ++ rest). cbn [fst].
  split. { change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. exact FC'. }
  split; [exact FL32|]. split; [exact FL8|].
  split.
  { eapply (rw_cells_transport _ _ m m'); [exact BUF | exact MU | exact WM |].
    cbn. unfold zlength in *. lia. }
  split; [| split; [exact BHI| exact BGLO]]. unfold zlength in *. cbn [length]. rewrite length_app. unfold zb. rewrite length_map. lia.
Qed.

Theorem stdio_write_flush_proofA : stdio_write_flush_stmt.
Proof.
  unfold stdio_write_flush_stmt. intros until canary. intros SINK A0 A1 A2 ST LO GLO SPHI SEPB SSP MI RSTK RIMG RB _.
  exact (stdio_write_flush_coreA St B RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m buf st lo canary SINK A0 A1 A2 ST LO GLO SPHI SEPB SSP MI RSTK RIMG RB).
Qed.

End CANSEC1.
