(* SPDX-License-Identifier: MIT *)
(* REWALK dc1 (twin was RED at the handle's alignment arm): the both image's gz_decomp
   has a 160-byte frame (six locals at 8 .. 48: the handle's alignment bits, three slow-path constants, &junk and its
   shadow address), the alignment check (UBSan) after the saves, B's registers (s9 the shadow base, s10 had, s7
   inflate's last answer, s8 = -3, s1 = -2, s11 avail_out's shadow address; DR keeps the ASan text's parameter order), and UBSan's
   wrap / NULL checks on next_out - x.have in the tail.  GD_ER is B's 0x8d878 (the twin kept A's 0xa5c08). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require RLook PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzLibContractsB GzKeepB GzReadKitB WalkB KitB GzLookKitB UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzlookB PGzavailB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require KitBW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Definition GD : Z := 0x8d460.
Definition GD_AV : Z := 0x8d538.     (* return from gz_avail *)
Definition GD_ER : Z := 0x8d838.     (* return from gz_error(Z_BUF_ERROR) *)
Definition GD_TL : Z := 0x8d6fc.     (* the tail: x.have, x.next, the result *)
Definition GD_GAV : Z := 0x8d914.    (* gz_avail *)
Definition GD_GERR : Z := 0x88d4c.   (* gz_error *)
Definition GD_EMSG : Z := 0x22d00.   (* "unexpected end of file" *)

(** gz_decomp's frame from its sp (both image, 160 bytes): slot 0, the six locals at 8 .. 48 (the handle's
    alignment bits, three slow-path constants, &junk and junk's shadow address), then s11 down to s0, and ra. *)
Definition gd_frame (j : list byte) (b8 b16 b24 b32 b40 b48 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word)
    : list cell :=
  [CB 8 j; C8 b8; C8 b16; C8 b24; C8 b32; C8 b40; C8 b48;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* UBSan's NULL check of a pointer difference ([snez] / [seqz], [xor]ed), as projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzU/URAvail.v closes it *)
Local Ltac ucmpB K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (pos mode fd path size want inp outp direct jk how start eof past level strategy reset skip msg : Z).
Variables (pa pd pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

(** The head as [RLook.glk_hd] (junk and again as word cells), at any x.have / x.next / again / err. *)
Local Notation dhd hv nx ag er :=
  (RLook.glk_hd hv nx pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip er
                msg pa pd pad1).
Local Notation zpub ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The registers between the calls (both image): s0 = state; s1 = -2; s2, s4, s5 = &avail_out, &avail_in, &strm;
    the shadow addresses of avail_in and avail_out in s6 and s11; s8 = -3, s9 = the shadow base; s3 the result code,
    s10 = had ([s9v]), s7 = inflate's last answer ([s11v]).  The parameters keep the ASan text's names and order. *)
Local Notation DR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -160)) gp tp t0 t1 t2 (wz A) (wz (-2)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A + 168)) s3v (wz (A + 144)) (wz (A + 136)) (wz ((A + 144) ≫ 3 + SHB)) s11v (wz (-3)) (wz SHB) s9v
       (wz ((A + 168) ≫ 3 + SHB)) t3 t4 t5 t6).

(** The entry: the frame pushed, the handle's alignment check (UBSan), the addresses and slow-path constants set,
    avail_in = 0: gz_avail(state). *)
Lemma gd14_entry : forall (Σ : rts RT) (usp lo hv nx ag er no ao : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 160 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (dhd hv nx ag er) -> rw_cells bsegs m (A + 136) (zpub 0 no ao) ->
  0 <= ao < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                               (b8 b16 b24 b32 b40 b48 : word) (j : list byte),
      ms' = MS (DR (wz GD_AV) usp gp tp t0' t1' t2' (wz A) a1' a2' a3' a4' a5' a6' a7' s3 (wz ao) (wz 0)
                   t3' t4' t5' t6') F (wz GD_GAV) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -160) (gd_frame j b8 b16 b24 b32 b40 b48 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -160)
      /\ rw_cells bsegs m' A (dhd hv nx ag er) /\ rw_cells bsegs m' (A + 136) (zpub 0 no ao)
      /\ munch [(usp - 160, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GD m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH ZP Hao MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GD, GD_AV, GD_GAV, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold RLook.glk_hd in GH. unfold zs_head in ZP.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 160, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 160, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 160%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 160 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* mv s0; the handle's alignment (UBSan); its low bits spilled at 8 *)
  zstep. zstep. zstep. ubr Kh.
  lstep.
  (* the shadow base; the check on avail_out passes *)
  do 3 zstep.
  do 4 zstep. zstep. zstep. first [if_lit | br K0].
  (* s7 = Z_OK, &strm, had, &avail_in, &junk; the slow-path constants at 24, 32, 16, &junk at 40, its shadow at 48 *)
  zstep. zstep. zstep. try rewrite sx32_wz by lia.
  zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. zstep. lstep.
  zstep. zstep. zstep. lstep.
  zstep. lstep.
  zstep. lstep.
  zstep.
  (* the loop's head: the check on avail_in passes; avail_in = 0 *)
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  (* mv a0,s0; jal gz_avail *)
  zstep. zstep.
  apply evt_done. do 22 eexists. split; [reflexivity|].
  split; [unfold gd_frame; exact FR|]. split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|].
  split; [unfold zs_head; exact ZP|].
  split; [first [exact MU | replace (usp - 160) with (usp + -160) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** gz_avail returned -1: the result code is state->err; to the tail. *)
Lemma gd14_av_m1 : forall (Σ : rts RT) (usp hv nx ag er : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (dhd hv nx ag er) -> - 2 ^ 31 <= er < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' : word,
      ms' = MS (DR (wz GD_AV) usp gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 (wz er) s9v s11v t3 t4 t5 t6) F (wz GD_TL) fc
               None m (seg_rom bsegs))
    (MS (DR (wz GD_AV) usp gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6) F (wz GD_AV) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Her MI.
  unfold GD_AV, GD_TL in *. unfold RLook.glk_hd in GH.
  (* li a1,-1; beq a0,a1: taken; the check on err passes; s3 = err; the check on avail_out passes *)
  zstep. zstep. first [if_lit | br K0].
  do 5 zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. first [if_lit | br K2].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_avail returned 0, avail_in is still 0 and there is no stall: gz_error(state, Z_BUF_ERROR, "unexpected end of
    file"). *)
Lemma gd14_av_0 : forall (Σ : rts RT) (usp hv nx er no ao : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (dhd hv nx 0 er) -> rw_cells bsegs m (A + 136) (zpub 0 no ao) -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (DR (wz GD_ER) usp gp tp t0 t1 t2 (wz A) (wz (-5)) (wz GD_EMSG) a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6)
               F (wz GD_GERR) fc None m (seg_rom bsegs))
    (MS (DR (wz GD_AV) usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6) F (wz GD_AV) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH ZP MI.
  unfold GD_AV, GD_ER, GD_GERR, GD_EMSG in *. unfold RLook.glk_hd in GH. unfold zs_head in ZP.
  (* li a1,-1; beq: not taken; the check on avail_in passes; avail_in = 0: to 0x8d82c *)
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  (* the check on again passes; again = 0: to 0x8d864 *)
  do 5 zstep. first [if_lit | br K3].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K4].
  (* the message, Z_BUF_ERROR, the state; jal gz_error *)
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** gz_error returned: the result code is inflate's last answer (s7); to the tail. *)
Lemma gd14_er : forall (Σ : rts RT) (usp : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' : word,
      ms' = MS (DR (wz GD_ER) usp gp tp t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 s11v s9v s11v t3 t4 t5 t6) F (wz GD_TL) fc None
               m (seg_rom bsegs))
    (MS (DR (wz GD_ER) usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6) F (wz GD_ER) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN MI.
  unfold GD_ER, GD_TL in *.
  (* mv s3,s7; the check on avail_out passes *)
  zstep. zstep. zstep. first [if_lit | br K0].
  apply evt_done. eexists. reflexivity.
Qed.

(** The tail with the result code [rc] in s3 and avail_out still [had]: x.have = 0, x.next = next_out (with UBSan's
    wrap / NULL checks on next_out - x.have), the saved registers back; 0 when [rc] is Z_OK, else -1. *)
Lemma gd14_tail : forall (Σ : rts RT) (usp lo hv nx ag er ain no ao rc : Z) (j : list byte)
    (b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -160)
    (gd_frame j b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -160) -> lo <= usp - 160 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (dhd hv nx ag er) -> rw_cells bsegs m (A + 136) (zpub ain no ao) ->
  0 <= ao < 2 ^ 31 -> 0 <= no < 2 ^ 64 -> rc <> 1 -> - 2 ^ 31 <= rc < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz (if rc =? 0 then 0 else -1)) a1' a2' a3' a4' a5' a6' a7'
                    cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp /\ rw_cells bsegs m' A (dhd 0 no ag er) /\ rw_cells bsegs m' (A + 136) (zpub ain no ao)
      /\ munch [(A, A + 16)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (DR ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz rc) (wz ao) s11v t3 t4 t5 t6) F (wz GD_TL) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hao Hno Hrc1 Hrc MI.
  unfold GD_TL, gd_frame in *. unfold RLook.glk_hd in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A, A + 16)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 16)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* the check on x.have passes; avail_out; x.have = had - avail_out *)
  do 4 zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K0].
  zstep. zstep.
  ls.
  (* the check on next_out passes; next_out; x.have zero-extended *)
  do 4 zstep. first [if_lit | br K1].
  do 3 zstep.
  try rewrite !Z.sub_diag.
  (* UBSan: next_out - x.have neither wraps nor turns NULL *)
  zstep. first [ubr Kw1 | brf Kw1; [exfalso; lia |]].
  do 5 zstep. first [ubr Kw2 | brf Kw2; [ucmpB Kw2 |]].
  (* the check on x.next passes; x.next = next_out - x.have *)
  do 5 zstep. first [if_lit | br K2].
  zstep. zstep.
  ls.
  rewrite Z.sub_diag in GH. change (bv_swrap 32 0) with 0 in GH.
  change (0 mod 18446744073709551616) with 0 in GH. change (0 mod 4294967296) with 0 in GH.
  replace (no + - 0) with no in GH by lia.
  (* bne s3,1: the code is not Z_STREAM_END; seqz, -1; the epilogue *)
  zstep. brf K3.
  2: { exfalso.
       first [ (apply Hrc1; apply (mod64_int_eq_l _ _ K3); lia)
             | (lazymatch type of K3 with ?T => fail 2 "K3TYPE" T end) ]. }
  zstep. zstep.
  do 16 zstep. release_frame FR ST usp.
  replace (Z.b2z (rc mod 18446744073709551616 <? 1) + -1) with (if rc =? 0 then 0 else -1)
    by (destruct (Z.eqb_spec rc 0) as [E|N];
        [rewrite E; reflexivity
        | destruct (Z.ltb_spec (rc mod 18446744073709551616) 1) as [L|L];
          [exfalso; Z.div_mod_to_equations; lia| reflexivity]]).
  apply evt_done. do 15 eexists.
  split; [first [reflexivity | lazymatch goal with |- ?G => fail 2 "RETGOAL" G end]|].
  split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.

(* ------------------------------------------------------------------------- *)
(* The handle after gz_error, at bsegs (plain GzR/PDecomp's [pd_ge_rel])     *)
(* ------------------------------------------------------------------------- *)

Section RelA.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.

(** The handle after gz_error, its head and message written, the z_stream's public part as given, the rest kept
    ([PDecomp.pd_kept]) and [out] still in place.  The text of plain GzR/PDecomp's [pd_ge_rel], at [bsegs]. *)
Lemma gdA_ge_rel : forall (m m' : mem) (g : G) h e mg nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
                          p1 p2,
  (h = 0 \/ h = x_have (g_x g)) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps bsegs (PDecomp.pd_kept addr dblocks iblocks g) m m' -> u8arr bsegs m' outp (gz_bytes (b_data (g_out g))) ->
  rw_cells bsegs m' (addr (g_self g))
    (head_cells addr (PDecomp.pd_ge g h e mg) nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g))) ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (PDecomp.pd_ge g h e mg).
Proof.
  intros m m' g h e mg nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hh Hf Hmem Hz Hdisj Hrng Hzs Hm Hs Hsrc KP U Hhead Hmsg.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hs) as (pi & Epi & Einp).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  subst inp outp.
  set (pre := [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (PDecomp.pd_gz_fp_rd addr dblocks iblocks g pi po Hs Epi Epo).
  assert (Efp' : gz_fp addr dblocks iblocks (PDecomp.pd_ge g h e mg)
                 = pre ++ fp_of addr (msg_allocs (PDecomp.pd_ge g h e mg)) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (PDecomp.pd_gz_fp_rd addr dblocks iblocks (PDecomp.pd_ge g h e mg) pi po Hs Epi Epo).
  assert (Eoe : fp_of addr (PDecomp.pd_own_err dblocks iblocks g) = tl pre ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold PDecomp.pd_own_err, buf_allocs, fp_of. rewrite Epi, Epo. cbn [app map fst snd]. reflexivity. }
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply GzComp.ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply GzComp.ivs_disjoint_app in Drest. destruct Drest as (_ & Dz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a)
                                        (fp_of addr (z_allocs dblocks iblocks g))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q)
                   (pre ++ fp_of addr (z_allocs dblocks iblocks g))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. destruct (Hmsg q cs Em) as (_ & Hq1 & Hq2 & Hq3). rewrite Eoe in Hq3.
    split; [| split; assumption]. unfold pre in Hq3 |- *. cbn [tl app] in Hq3 |- *. exact Hq3. }
  assert (KI : In (addr pi, addr pi + zlen (b_data (g_in g))) (PDecomp.pd_kept addr dblocks iblocks g)).
  { right. unfold buf_allocs. rewrite Epi. left. reflexivity. }
  assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (PDecomp.pd_kept addr dblocks iblocks g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|].
  split.
  { exact Hzs. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split.
    { intros Hol' Hhv. destruct Hh as [Eh|Eh]; [exfalso; apply (Hhv Hm); exact Eh|].
      apply Hf3; [exact Hol'|]. intros Hmr. rewrite <- Eh. exact (Hhv Hmr). }
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg0).
    split.
    { intros _. apply (GzCall.u8arr_agree bsegs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact KP| exact KI| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split; [intros _; exact U|].
    split.
    { intros Ha. destruct (Hsrc Ha) as (off & Eoff). specialize (Huser Ha). rewrite Eoff in Huser.
      change (s_src (g_strm (PDecomp.pd_ge g h e mg))) with (s_src (g_strm g)). rewrite Eoff. cbv iota.
      exact Huser. }
    split.
    { apply (GzCall.u8arr_agree bsegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (PDecomp.pd_ge g h e mg))) with (s_z (g_strm g)).
    change (gz_live (PDecomp.pd_ge g h e mg)) with (gz_live g).
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps bsegs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. apply in_fp. apply in_or_app. right. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree bsegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (Hzrd _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (Hzri m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp'. unfold msg_allocs. change (g_msg (PDecomp.pd_ge g h e mg)) with mg.
  split.
  - apply GzComp.ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply GzComp.ivs_disjoint_app. split; [destruct mg as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dz|].
      destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
      apply Forall_app in Hs'. destruct Hs' as [_ Hs']. eapply Forall_impl; [| exact Hs'].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
        rewrite Forall_forall in Hs'. specialize (Hs' a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rz].
    destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

End RelA.

(* ------------------------------------------------------------------------- *)
(* gz_decomp's contract                                                      *)
(* ------------------------------------------------------------------------- *)

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGz_decomp = GD.
Hypothesis Hpca : pc_of FGz_avail = GD_GAV.
Hypothesis Hpce : pc_of FGz_error = GD_GERR.
Hypothesis Hstk : 160 + RT_STACK <= stack_of FGz_decomp /\ 160 + stack_of FGz_avail <= stack_of FGz_decomp
                  /\ 160 + stack_of FGz_error <= stack_of FGz_decomp.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** gz_decomp takes no fake frame of its own; its credits and live chunks are gz_avail's and gz_error's (each at most
    once on the empty file). *)
Hypothesis Hres : (fk_of FGz_avail <= fk_of FGz_decomp)%nat /\ (fk_of FGz_error <= fk_of FGz_decomp)%nat
                  /\ 0 <= cr_of FGz_avail /\ 0 <= cr_of FGz_error
                  /\ cr_of FGz_avail + cr_of FGz_error <= cr_of FGz_decomp
                  /\ (lv_of FGz_avail + lv_of FGz_error <= lv_of FGz_decomp)%nat.
(** The instance laws, as in PGzlookOkB / PGzungetcOkB. *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
(** A stream's blocks: at most 5 (as PGzungetcOkB's [Hiblen]), so gz_error's other blocks are at most 8. *)
Hypothesis Hiblen : forall i, (length (iblocks i) <= 5)%nat.
(** The callees: gz_avail in its "D" form, gz_error. *)
Hypothesis AVAILD :
  PGzavailB.gz_avail_stmtAD gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    cl_live cl_frames rd_eof RT nstep fk_of (cr_of FGz_avail) (lv_of FGz_avail).
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation implMA := (implMA bsegs node nstep obsF).
Local Notation rpos := (GzReadContracts.rd_pos bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation envA := (env_A addr env cl_live cl_frames RT).

(** "unexpected end of file" (0x23e60) is a literal the runtime keeps addressable (its ACC_LITS row), with one 0
    byte of rodata after its NUL up to the next 8-aligned address (strlen reads words). *)
Lemma gdA_lit : ro_litA RT GD_EMSG (zlen msg_unexpected_eof + 1).
Proof.
  assert (E : zlen msg_unexpected_eof + 1 = 23) by reflexivity. rewrite E.
  unfold ro_litA, GD_EMSG. split; [lia|]. split; [unfold SEGTOP_A; lia|].
  intros Σ0 m0 HA0. pose proof (af_acc_lits RT AF Σ0 m0 HA0) as H. rewrite Forall_forall in H.
  apply (H (0x22d00, 23)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

Lemma gdA_msg_ro : ro_bytes bsegs GD_EMSG (gz_bytes (msg_unexpected_eof ++ [0])).
Proof. unfold GD_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma gdA_msg_slack : ro_bytes bsegs (GD_EMSG + zlen msg_unexpected_eof + 1) (gz_bytes [0]).
Proof. unfold GD_EMSG. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma gdA_msg_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GD_EMSG msg_unexpected_eof.
Proof.
  intros m Hmi. split.
  - unfold GD_EMSG. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_unexpected_eof. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** The model on the empty file (plain PDecomp's [pd_model] under implMA): gz_avail; its -1 gives state->err as the
    code; else avail_in is still 0 and (no stall) gz_error(Z_BUF_ERROR) runs, the code Z_OK. *)
Lemma gdA_model : forall (g : G) user s (Q : G * list Z * Z -> St -> config -> Prop) c,
  s_ain (g_strm g) = 0 ->
  implMA (gz_avail gops gfuel g) s (fun z s1 c1 =>
    (snd z = -1 -> g_err (fst z) <> 1 /\
       implMA (mret (PDecomp.pd_fin (fst z) user (s_aout (g_strm g)), @nil Z, if g_err (fst z) =? 0 then 0 else -1)) s1
         Q c1)
    /\ (snd z <> -1 -> s_ain (g_strm (fst z)) = 0 /\ g_again (fst z) = 0 /\
          implMA (gz_error gops (fst z) Z_BUF_ERROR (Some msg_unexpected_eof)) s1
            (fun g' s2 c2 => implMA (mret (PDecomp.pd_fin g' user (s_aout (g_strm g)), @nil Z, 0)) s2 Q c2) c1)) c ->
  implMA (gz_decomp gops gfuel g user) s Q c.
Proof.
  intros g user s Q c Eain H. unfold gz_decomp. cbv zeta.
  destruct gfuel as [|n].
  { cbn [gz_decomp_loop]. apply (gk_gbind gops gbind_mbind nstep Hnobs). rewrite gunr_munr. apply implMA_unr. }
  cbn [gz_decomp_loop]. rewrite Eain. change (0 =? 0) with true. cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). apply (gk_gbind gops gbind_mbind nstep Hnobs).
  eapply implMA_mono; [exact H|]. intros [ga ra0] s1 c1 [Hm1 H0]. cbn [fst snd] in Hm1, H0. cbv beta iota.
  destruct (Z.eq_dec ra0 (-1)) as [Er|Er].
  - subst ra0. destruct (Hm1 eq_refl) as [Hne Hev]. change (-1 =? -1) with true. cbv beta iota.
    apply (gk_gret gops gret_mret nstep). cbv beta iota.
    replace (g_err ga =? Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; unfold Z_STREAM_END; exact Hne).
    cbv beta iota. rewrite gret_mret. unfold PDecomp.pd_fin in Hev. cbv zeta in Hev. exact Hev.
  - destruct (H0 Er) as (Ea & Eag & Himp). replace (ra0 =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er).
    cbv beta iota. rewrite Ea. change (0 =? 0) with true. cbv beta iota.
    rewrite Eag. change (0 =? 0) with true. cbv beta iota.
    apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact Himp|]. intros g' s2 c2 Hev. cbv beta.
    apply (gk_gret gops gret_mret nstep). cbv beta iota.
    change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
    rewrite gret_mret. unfold PDecomp.pd_fin in Hev. cbv zeta in Hev. exact Hev.
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (Bo : Z) (user : bool).
Variable Σ : rts RT.
Local Notation A := (addr (g_self g0)).
Local Notation had := (s_aout (g_strm g0)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g0)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_decomp.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_decomp <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGz_decomp <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGz_decomp) <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hmode : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.
Hypothesis Hhv0 : x_have (g_x g0) = 0.
Hypothesis Ehow0 : g_how g0 = GZIP.
Hypothesis Hhad : 0 <= had < 2 ^ 31.
Hypothesis HBo : 0 <= Bo < 2 ^ 63.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HcE : rw_cells bsegs mE (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)].

(** gz_decomp's contract's post at this call. *)
Definition gdA_Q (r : G * list Z * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst (fst r))))
                    (fun r s' m' a0' => rpos g0 A (fst (fst r), snd r) s' m' a0'
                                        /\ (snd r = 0 -> g_eof (fst (fst r)) = 1) /\ snd (fst r) = []
                                        /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_decomp <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_decomp)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g0)) (owned (Some (fst (fst r)))).

Lemma gdA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 160
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 160 /\ A + 248 <= lo.
Proof.
  pose proof HgfE as [_ Hok]. destruct (Hok g0 eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'.
  unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _).
  split; [exact HA0|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|].
  split; [exact LOW|]. split; [lia| exact HAlo'].
Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma gdA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gz_decomp's frame) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma gdA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

Local Ltac gdA_pre :=
  pose proof gdA_facts as (HA0 & HAh & LOS & LO144 & USPH & USP16 & LOW & LRT & HAlo');
  pose proof Hstk as (Hs1 & Hs2 & Hs3);
  pose proof Hres as (Hfk1 & Hfk2 & Hc1r & Hc2r & Hc3r & Hl3r);
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw);
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).

(** After the frame's own stores (below the entry's sp): the world at the lower sp, the handle as it was. *)
Lemma gdA_push : forall (m1 : mem),
  munch [(bv_unsigned sp - 160, bv_unsigned sp)] mE m1 -> wmono bsegs mE m1 -> mem_inv bsegs m1 ->
  envA Σ c sE m1 (owned (Some g0)) (wz (bv_unsigned sp + -160)) tp lo /\ ART RT Σ m1 /\ frame c sE sE mE m1 sp []
  /\ gzh sE m1 A (Some g0).
Proof.
  intros m1 MU1 WM1 MI1. gdA_pre.
  pose proof (Lssep _ _ _ _ _ _ _ HenvE0) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -160)) = usp + -160) by (apply unsigned_lit; ul).
  split.
  { split; [| split; [exact HtpE| split; [exact HliveE| split; [exact HclE| split; [exact HcfE| exact HbdE]]]]].
    apply (Lpush c sE mE m1 (owned (Some g0)) sp (wz (usp + -160)) tp lo HenvE0);
      [rewrite ESP1; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  split.
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul. }
  split.
  { exact (Lloc c sE mE m1 sp [] (usp - 160) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])). }
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g0))) mE m1).
  { apply (disj_all_keeps bsegs _ _ mE m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [xa ya] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g0 HgfE
           (proj1 (pf_api_read g0 Her0 Hmode g0 eq_refl)) KEEP).
Qed.

(** The registers between the calls (the walks' [DR]). *)
Local Notation DRR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s9v s11v t3 t4 t5 t6 :=
  (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz A) (wz (-2)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (A + 168)) s3v (wz (A + 144)) (wz (A + 136)) (wz ((A + 144) ≫ 3 + SHB)) s11v (wz (-3)) (wz SHB) s9v
       (wz ((A + 168) ≫ 3 + SHB)) t3 t4 t5 t6).

(** Inside gz_decomp's frame at the runtime state [Σa], with the handle [g] at [A]: at GZIP, next_out / avail_out
    as the caller set them (the model's avail_out and the cell both [had]). *)
Definition gdA_inv (Σa : rts RT) (g : G) (s : St) (m : mem) (j : list byte) (b8 b16 b24 b32 b40 b48 : word) : Prop :=
  envA Σa c s m (owned (Some g)) (wz (bv_unsigned sp + -160)) tp lo /\ ART RT Σa m /\ frame c sE s mE m sp ERRNO_IV
  /\ rw_cells bsegs m (bv_unsigned sp + -160) (gd_frame j b8 b16 b24 b32 b40 b48 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_er (Some g) /\ rd_ok rd_eof (Some g) s /\ same_pos g0 g
  /\ g_how g = GZIP /\ s_aout (g_strm g) = had
  /\ rw_cells bsegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)]
  /\ rt_frames RT Σa = rt_frames RT Σ /\ rt_sp0 RT Σa = rt_sp0 RT Σ /\ rt_vsh RT Σa = rt_vsh RT Σ
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g0)) (owned (Some g)).

(** The tail from [GD_TL] with the handle [g] and the code [r] in s3 (0, or the error gz_avail left): x.have = 0,
    x.next = next_out, the return with 0 or -1: the contract's post. *)
Lemma gdA_tail : forall (Σa : rts RT) (PMa : Model -> Prop) (g : G) (r : Z) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (j : list byte) (b8 b16 b24 b32 b40 b48 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word)
    (cf : config),
  mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (DRR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) (wz had) s11v t3 t4 t5 t6) F (wz GD_TL) fc
                         None m (seg_rom bsegs))) cf ->
  gdA_inv Σa g s m j b8 b16 b24 b32 b40 b48 ->
  - 2 ^ 31 <= r < 2 ^ 31 -> r <> 1 ->
  (r <> 0 -> g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR) -> (r = 0 -> g_eof g = 1) -> frm0 fc ->
  rt_credit RT Σ - cr_of FGz_decomp <= rt_credit RT Σa ->
  (length (rt_live RT Σa) <= length (rt_live RT Σ) + lv_of FGz_decomp)%nat ->
  implMA (mret (PDecomp.pd_fin g user had, @nil Z, if r =? 0 then 0 else -1)) s gdA_Q cf.
Proof.
  intros Σa PMa g r s m F fc j b8 b16 b24 b32 b40 b48 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 cf
         Hms HA INV Hr Hr1 Hrerr Hreof Hfc CRa LVa.
  pose proof INV as (Henv & HART & Hfr & FRm & Hgz & Hm & Her & Hrok & Hpos & Ehow & Eao & Hc & FRSa & SPa & VSa & LKa).
  gdA_pre.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA0' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd0 & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  pose proof (PGzavailB.gav_zs_fix m _ _ _ _ _ _ _ _ _ Bo had Hzs Hc) as ZP.
  pose proof (PGzlookB.glk_hd_ofA g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  assert (INA : In (A, 248) (rt_live RT Σa)) by (rewrite Hfile; inversion Hlive; assumption).
  assert (LOWa : rt_sp0 RT Σa - STACK_WIN <= lo) by (rewrite SPa; exact LOW).
  set (xn := if user then x_next (g_x g) else s_nout (g_strm g)).
  assert (Hxn : 0 <= xn <= 2 * g_size g).
  { pose proof Hgok as (_ & Hnx & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hno & _).
    unfold xn. destruct user; lia. }
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -160)) = usp + -160) by (apply unsigned_lit; ul).
  rewrite ESP1 in STK.
  rewrite (PDecomp.pd_fin_h g user had Eao). fold xn.
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σa PMa (cfg_model cf) _ _ cf Hms (asta_pin RT Σa PMa _ cf HA)).
  { intros ms <-. eapply gd14_tail;
      first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact HART | exact LOWa | exact INA | exact FRm | exact STK
            | exact USPH | exact LOS | exact HAlo | exact GH | exact ZP | exact Hhad | exact MI | exact Hr1 | exact Hr
            | lia ]. }
  intros c6 HA6. unfold gdA_Q. exists Σa.
  split; [| split; [exact FRSa| split; [exact CRa| split; [exact SPa| split; [exact VSa| split; [exact LVa|
    exact LKa]]]]]].
  apply (asta_mono RT Σa (fun _ => True) _ _ c6 (asta_true RT Σa _ _ c6 HA6)).
  intros ms (m' & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK' & GH' & ZP' & MU &
             WM & MI').
  (* env: the head writes are the handle's own, then the frame pops *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -160))) :: fp_of addr (owned (Some g))) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [| exact I]. change (fp_of addr (owned (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- Hfile in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv0 MUo WM MI') as [Henv0' Hfr'].
  destruct (stk_split bsegs m' lo (usp + -160) usp STK' ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s m' (owned (Some g)) sp (wz (usp + -160)) tp lo sE mE (owned (Some g0)) Henv0' HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv4.
  pose proof (Lmono c s s m m' sp (wz (usp + -160)) [] ERRNO_IV Hfr' ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  assert (ART' : ART RT Σa m').
  { apply (ART_of_munch RT AF Σa m m' _ lo HART LOWa MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia]. }
  (* the handle at the exit *)
  pose proof (PGzlookB.glk_hd_toA (PDecomp.pd_h xn g) m' A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g_seek g) _ _ pad0
                pad1 Hm L16 GH') as GH2.
  assert (ZP2 : rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM)
                  (zs_head ni (s_ain (g_strm (PDecomp.pd_h xn g))) ti Bo had to p1 p2)).
  { rewrite <- Hfile. change (s_ain (g_strm (PDecomp.pd_h xn g))) with (s_ain (g_strm g)). rewrite Eain. exact ZP'. }
  rewrite Hfile in GH2, Hz.
  assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
                    (PDecomp.pd_h xn g)).
  { refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
              (KitBW.zrd_frame_of_keep addr zrd dblocks Hzrd) (KitBW.zri_frame_of_keep addr zri iblocks Hzri)
              m m' g (PDecomp.pd_h xn g) Bo inp outp (g_start g) skip ni ni Bo ti to (g_how g) (g_eof g) (g_past g) rst
              had pad0 pad1 p1 p2 nxt (g_start g) skip no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hmem Hz Hdisj
              Hrng _ WM GH2 ZP2 _ Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
              eq_refl).
    - eapply munch_weaken; [| exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. split; [lia| exact I].
    - eapply PDecomp.pd_fields_h; [exact Hfields| exact Hm]. }
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [split; [exact Henv4| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf|
      exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)|].
    split; [apply keeps_nil|].
    cbv beta. cbn [fst snd].
    split; [| split; [| split; [reflexivity| exact (gdA_eca _ _ _ _ _ _ Henv4)]]].
    2: { intros E. apply Hreof. destruct (Z.eq_dec r 0) as [E0|N]; [exact E0|].
         exfalso. replace (r =? 0) with false in E by (symmetry; apply Z.eqb_neq; exact N). discriminate E. }
    unfold rd_pos. split; [| split].
    + unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
      split; [destruct (r =? 0); [left| right]; reflexivity|]. split; [exact Hm|].
      split; [| split].
      * split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|].
        intros g1 E. injection E as <-. split; [exact (PDecomp.pd_ok_h g xn Hgok Hxn)| split; assumption].
      * intros g1 E Hm1. injection E as <-. exact (PDecomp.pd_er_h g xn (Her g eq_refl) Hm1).
      * intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm).
    + destruct Hpos as (P1 & P2 & P3 & P4 & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
      change (0 = x_have (g_x g0)). rewrite Hhv0. reflexivity.
    + unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz|].
      intros E. destruct (Z.eq_dec r 0) as [E0|N]; [subst r; discriminate E| exact (Hrerr N)].
  - cbn [ms_mem]. split; [exact ART'| split; [exact MI'| exact STK']].
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input, by its contract; it returns to
    [GD_ER], and the tail runs with the code Z_OK. *)
Lemma gdA_err : forall (Σa : rts RT) (PMa : Model -> Prop) (g : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (j : list byte) (b8 b16 b24 b32 b40 b48 t0 t1 t2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (DRR (wz GD_ER) t0 t1 t2 (wz A) (wz (-5)) (wz GD_EMSG) a3 a4 a5 a6 a7 s3v (wz had) (wz 0)
                              t3 t4 t5 t6) F (wz GD_GERR) fc None m (seg_rom bsegs))) cf ->
  gdA_inv Σa g s m j b8 b16 b24 b32 b40 b48 -> g_eof g = 1 -> frm0 fc ->
  rt_credit RT Σ - (cr_of FGz_decomp - cr_of FGz_error) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lv_of FGz_error <= length (rt_live RT Σ) + lv_of FGz_decomp)%nat ->
  implMA (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) s
    (fun g' s2 c2 => implMA (mret (PDecomp.pd_fin g' user had, @nil Z, 0)) s2 gdA_Q c2) cf.
Proof.
  intros Σa PMa g s m F fc j b8 b16 b24 b32 b40 b48 t0 t1 t2 a3 a4 a5 a6 a7 s3v t3 t4 t5 t6 cf Hfd Hms HA INV Heof1 Hfc CRa LVa.
  pose proof INV as (Henv & HART & Hfr & FRm & Hgz & Hm & Her & Hrok & Hpos & Ehow & Eao & Hc & FRSa & SPa & VSa & LKa).
  gdA_pre.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA0' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd0 & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc' & Hplen & _).
  pose proof (PDecomp.pd_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (PDecomp.pd_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc']. }
  destruct (Hz1 Hsz) as (iz & Ezi).
  pose proof Hfields as (Hfi & Hfo & _). destruct (Hfi Hsz) as (pi & Epi & Einp).
  destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hlen9 : (length (PDecomp.pd_own_err dblocks iblocks g) <= 9)%nat).
  { unfold PDecomp.pd_own_err, buf_allocs, z_allocs. rewrite Epi, Epo', Ezi. cbn [app length].
    pose proof (Hiblen iz). lia. }
  assert (INA : In (A, 248) (rt_live RT Σa)) by (rewrite Hfile; inversion Hlive; assumption).
  assert (LOWa : rt_sp0 RT Σa - STACK_WIN <= lo) by (rewrite SPa; exact LOW).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -160)) = usp + -160) by (apply unsigned_lit; ul).
  rewrite ESP1 in STK.
  pose proof (ERRA g Z_BUF_ERROR (Some msg_unexpected_eof) GD_EMSG (PDecomp.pd_own_err dblocks iblocks g)
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA0) ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin Hlen9 HOdisj Hmok
                Hmsgr) as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite <- Hfile in EC. rewrite Hpce in EC.
  assert (Henv' : envA Σa c s m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g)
                    (wz (usp + -160)) tp lo).
  { assert (LB1 : (length (rt_live RT Σa) <= length (cl_live c)
                     + length ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ PDecomp.pd_own_err dblocks iblocks g))%nat)
      by (rewrite <- (Permutation_length HOperm); exact Hbd).
    exact (conj (Lperm _ _ _ _ _ _ _ _ HOperm Henv0) (conj Htp (conj (Permutation_Forall HOperm Hlive)
             (conj Hcl (conj Hcf LB1))))). }
  eapply implMA_mono.
  { eapply EC.
    - exact Henv'.
    - cbv beta iota. split; [exact Hhead|]. split; [exact Hpath|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (gdA_msg_cstr m MI)|]. split; [exact gdA_msg_ro|].
      split; [vm_compute; intros Hc0; discriminate Hc0|]. split; [reflexivity|].
      split; [unfold GD_EMSG; lia|].
      split; [change (zlen msg_unexpected_eof) with 22; unfold GD_EMSG, SEGTOP_A; lia|].
      split; [intros _; exact gdA_lit|].
      intros _. exists (gz_bytes [0]). split; [exact gdA_msg_slack|].
      split; vm_compute; intros Hc0; discriminate Hc0.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact Hfd.
    - exact Hms.
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [exact LOWa|]. split; [lia|]. split; [lia|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA. }
  intros g' st2 cf2 (Σ3 & HC & FRS3 & CR3 & SP3 & VS3 & LV3 & LK3). cbv beta in LK3 |- *.
  destruct (ASTA_unpack RT Σ3 _ _ cf2 HC) as (ms2 & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Her2 & Hmok2 & _ & Hhead2 & Hmsg2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GD_ER; lia).
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (PDecomp.pd_ge g h e' mg) in *.
  (* what gz_error kept *)
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr (PDecomp.pd_own_err dblocks iblocks g)))
    by (left; reflexivity).
  assert (KPe : keeps bsegs (PDecomp.pd_kept addr dblocks iblocks g) m m2).
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. rewrite <- Hfile. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold PDecomp.pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (PDecomp.pd_own_err dblocks iblocks g)).
  { unfold PDecomp.pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left.
    reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr bsegs m2 outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree bsegs m m2 _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells bsegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply PGzavailB.gav_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  assert (Hc2 : rw_cells bsegs m2 (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)]).
  { eapply PGzavailB.gav_keeps_cells; [exact Hc| exact Hk2| exact KA| unfold GZ_OFF_STRM; lia|].
    unfold GZ_OFF_STRM, GZ_STATE_SIZE. cbn [cells_size csize Nat.add]. lia. }
  rewrite Hfile in Hz.
  pose proof (PDecomp.pd_ge_perm dblocks iblocks g h e' mg Hsz) as P2.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  assert (Henv3 : envA Σ3 c st2 m2 (owned (Some (PDecomp.pd_ge g h e' mg))) (wz (usp + -160)) tp lo).
  { assert (LB2 : (length (rt_live RT Σ3) <= length (cl_live c)
                     + length (owned (Some (PDecomp.pd_ge g h e' mg))))%nat)
      by (rewrite <- (Permutation_length P2); exact Hbd2).
    exact (conj (Lperm _ _ _ _ _ _ _ _ P2 Henv2a) (conj Htp2 (conj (Permutation_Forall P2 Hlive2)
             (conj Hcl2 (conj Hcf2 LB2))))). }
  pose proof (Lmono c s st2 m m2 sp (wz (usp + -160)) [] ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun _ _ => I)) as Fr2.
  assert (FR2 : rw_cells bsegs m2 (usp + -160)
                  (gd_frame j b8 b16 b24 b32 b40 b48 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FRm). intros yq Hyq.
    apply (Labove c s st2 m m2 (wz (usp + -160)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g))
                    (PDecomp.pd_ge g h e' mg)).
  { refine (gdA_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2 g h e' mg nxt inp outp
              start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm Hsz Hsrc
              KPe U2 _ _).
    - rewrite <- Hfile. exact Hhead2.
    - intros p bs Em. rewrite <- Hfile. exact (Hmsg2 p bs Em). }
  assert (Hgf2 : gzh st2 m2 A (Some (PDecomp.pd_ge g h e' mg))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|]. intros g1 E. injection E as <-.
    split; [| split; assumption].
    apply PDecomp.pd_ge_ok; [exact Hgok| exact Hh'|].
    destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia. }
  assert (Her2' : gz_er (Some (PDecomp.pd_ge g h e' mg))).
  { intros g1 E Hm1. injection E as <-.
    exact (PDecomp.pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1). }
  assert (Hrok2 : rd_ok rd_eof (Some (PDecomp.pd_ge g h e' mg)) st2).
  { intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)). }
  assert (Hpos2 : same_pos g0 (PDecomp.pd_ge g h e' mg)).
  { destruct Hpos as (P1 & P2' & P3 & P4 & P5). refine (conj P1 (conj P2' (conj P3 (conj _ P5)))).
    change (h = x_have (g_x g0)). rewrite Hhv0. destruct Hh' as [E|E]; [exact E| rewrite E, P4; exact Hhv0]. }
  assert (FRSx : rt_frames RT Σ3 = rt_frames RT Σ) by (rewrite FRS3; exact FRSa).
  assert (SPx : rt_sp0 RT Σ3 = rt_sp0 RT Σ) by (rewrite SP3; exact SPa).
  assert (VSx : rt_vsh RT Σ3 = rt_vsh RT Σ) by (rewrite VS3; exact VSa).
  assert (CRx : rt_credit RT Σ - cr_of FGz_decomp <= rt_credit RT Σ3) by lia.
  assert (LVx : (length (rt_live RT Σ3) <= length (rt_live RT Σ) + lv_of FGz_decomp)%nat) by lia.
  assert (T2 : gdA_inv Σ3 (PDecomp.pd_ge g h e' mg) st2 m2 j b8 b16 b24 b32 b40 b48).
  { unfold gdA_inv. split; [exact Henv3|]. split; [exact ART2|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)|].
    split; [exact FR2|]. split; [exact Hgf2|]. split; [exact Hm|]. split; [exact Her2'|]. split; [exact Hrok2|].
    split; [exact Hpos2|]. split; [exact Ehow|]. split; [exact Eao|]. split; [exact Hc2|].
    split; [exact FRSx|]. split; [exact SPx|]. split; [exact VSx|].
    exact (live_keep_trans _ _ _ _ _ _ _ LKa
             (live_keep_perm_r _ _ _ _ _ _ P2 (live_keep_perm_l _ _ _ _ _ _ HOperm LK3))). }
  pose proof Henv3 as (_ & _ & Hlive3 & _).
  assert (INA3 : In (A, 248) (rt_live RT Σ3)) by (rewrite Hfile; inversion Hlive3; assumption).
  (* gz_error's return: the code is inflate's last answer, Z_OK *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf2) _ _ cf2 mat_stable_true
            (asta_pin RT Σ3 _ _ cf2 HC')).
  { intros ms <-. eapply gd14_er; first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact INA3
                                        | exact MI2 | lia ]. }
  intros c3 HA3x. destruct (ASTA_unpack RT Σ3 _ _ c3 HA3x) as (ms3 & (a0' & ->) & HA3). clear HA3x.
  exact (gdA_tail Σ3 (pin (fun _ => True) (cfg_model cf2)) (PDecomp.pd_ge g h e' mg) 0 st2 m2 F2 fc2 j b8 b16 b24 b32 b40 b48
           _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c3 (pin_mat_stable _ _ mat_stable_true) HA3 T2 ltac:(lia) ltac:(lia)
           (fun N => False_ind _ (N eq_refl)) (fun _ => Heof1) Hfc2 CRx LVx).
Qed.

(** gz_decomp from its entry. *)
Lemma gdA_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GD mE)) cf ->
  implMA (gz_decomp gops gfuel g0 user) sE gdA_Q cf.
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  gdA_pre.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI0. pose proof HcallE as (ST0 & _).
  pose proof HgfE as Hgz0. destruct Hgz0 as [[Hfile0 Hrel0] Hok0].
  destruct (Her0 g0 eq_refl Hmode) as (EL & Edir & Eain & _).
  assert (Hsz : g_size g0 <> 0).
  { destruct EL as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehow0 in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel0 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead & Hzs & _).
  rewrite Eain in Hzs.
  pose proof (PGzavailB.gav_zs_fix mE _ _ _ _ _ _ _ _ _ Bo had Hzs HcE) as ZP.
  pose proof (PGzlookB.glk_hd_ofA g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hhead) as GH.
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -160)) = usp + -160) by (apply unsigned_lit; ul).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  apply gdA_model; [exact Eain|].
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply gd14_entry;
      first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0
            | exact USPH | exact LOS | exact HAlo | exact (af_client_consts RT AF Σ mE HartE) | exact GH | exact ZP
            | exact Hhad | exact MI0 | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (m1 & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & b8 & b16 & b24 & b32 & b40 & b48 & j &
               -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  destruct (gdA_push m1 MU1 WM1 MI1) as (Henv1 & ART1 & Fr1 & Hgf1).
  assert (Hc1 : rw_cells bsegs m1 (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)]).
  { apply (rw_cells_agree_nw bsegs mE m1 _ _ HcE). intros xq Hxq. apply MU1. cbn [outside]. split; [| exact I].
    cbv beta in Hxq. change (Z.of_nat (cells_size [C8 (wz Bo); C4 (wz had)])) with 12 in Hxq.
    unfold GZ_OFF_STRM in Hxq. lia. }
  (* gz_avail, in its D form *)
  pose proof (AVAILD g0 A Bo had Hsz) as AC. unfold call_contract_A in AC. rewrite Hpca in AC.
  eapply implMA_mono.
  { eapply AC.
    - exact Henv1.
    - cbv beta. split; [| split; [exact Hc1| exact (gdA_eca _ _ _ _ _ _ (proj1 Henv1))]].
      split; [split; [exact Hgf1| reflexivity]|]. split; [exact Hmode|].
      split; [exact Her0| exact Hrok0].
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [lia|]. split; [lia|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [g1 rr] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (((Ee0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1) & Hpos1 & Hlr1) & Hkp & Hc2 & _).
  cbn [fst snd] in Ee0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Hkp, Hc2.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GD_AV; lia).
  rewrite gzw_wz in Ee0. subst e0.
  destruct Hkp as (Eout1 & Enout1 & Eaout1 & Ehow1 & Heof1).
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  pose proof (Lmono c sE s' m1 m2 sp (wz (usp + -160)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  assert (FR2 : rw_cells bsegs m2 (usp + -160)
                  (gd_frame j b8 b16 b24 b32 b40 b48 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c sE s' m1 m2 (wz (usp + -160)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply gdA_out_errno; lia]. }
  assert (T1 : gdA_inv Σ2 g1 s' m2 j b8 b16 b24 b32 b40 b48).
  { unfold gdA_inv. split; [exact Henv2|]. split; [exact ART2|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I)) Fr2)|].
    split; [exact FR2|]. split; [exact Hgz2|]. split; [exact Hm1|]. split; [exact Her1|]. split; [exact Hrok1|].
    split; [exact Hpos1|]. split; [exact (eq_trans Ehow1 Ehow0)|]. split; [exact Eaout1|]. split; [exact Hc2|].
    split; [exact FRS2|]. split; [exact SP2|]. split; [exact VS2| exact LK2]. }
  pose proof Hgz2 as Hgz3. destruct Hgz3 as [[Hfile2 Hrel2] Hok2].
  destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                     pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & _).
  pose proof (PGzlookB.glk_hd_ofA g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead2) as GH2.
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _ & _ & _ & _ & _ & Herr1 & _ & _ & _ & _ & _ & _ & Hag1).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)) by (rewrite Hfile2; inversion Hlive2; assumption).
  assert (CRy : rt_credit RT Σ - cr_of FGz_decomp <= rt_credit RT Σ2) by lia.
  assert (LVy : (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv_of FGz_decomp)%nat) by lia.
  assert (CRz : rt_credit RT Σ - (cr_of FGz_decomp - cr_of FGz_error) <= rt_credit RT Σ2) by lia.
  assert (LVz : (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ) + lv_of FGz_decomp)%nat) by lia.
  split.
  - (* gz_avail's -1: the code is state->err; the tail *)
    intros Erm. subst rr. destruct Hlr1 as [_ Hlr]. specialize (Hlr eq_refl).
    assert (Herr1' : g_err g1 = Z_MEM_ERROR \/ g_err g1 = Z_DATA_ERROR).
    { destruct Herr1 as [E|[E|[E|E]]]; [exfalso; exact (proj1 Hlr E)| left; exact E| right; exact E|].
      exfalso. exact (proj2 Hlr E). }
    assert (Herr31 : - 2 ^ 31 <= g_err g1 < 2 ^ 31)
      by (destruct Herr1' as [E|E]; rewrite E; unfold Z_MEM_ERROR, Z_DATA_ERROR; lia).
    assert (Hne1 : g_err g1 <> 1)
      by (destruct Herr1' as [E|E]; rewrite E; unfold Z_MEM_ERROR, Z_DATA_ERROR; lia).
    assert (Hne0 : g_err g1 = 0 -> g_eof g1 = 1)
      by (intros E; exfalso; destruct Herr1' as [E'|E']; rewrite E' in E; unfold Z_MEM_ERROR, Z_DATA_ERROR in E; lia).
    split; [exact Hne1|].
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ2 _ _ cf' HC')).
    { intros ms <-. eapply gd14_av_m1; first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact INA2
                                             | exact GH2 | exact Herr31 | exact MI2 | lia ]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σ2 _ _ c2 HA2x) as (ms2 & (a0' & a1' & ->) & HA2). clear HA2x.
    exact (gdA_tail Σ2 (pin (fun _ => True) (cfg_model cf')) g1 (g_err g1) s' m2 F2 fc2 j b8 b16 b24 b32 b40 b48
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c2 (pin_mat_stable _ _ mat_stable_true) HA2 T1 Herr31 Hne1
             (fun _ => Hlr) Hne0 Hfc2 CRy LVy).
  - (* 0: avail_in is still 0, no stall: gz_error(Z_BUF_ERROR) *)
    intros Nrm. destruct Hrr as [Er0|Er1]; [subst rr| exfalso; exact (Nrm Er1)].
    specialize (Heof1 eq_refl).
    split; [exact Eain1|]. split; [exact Hag1|].
    rewrite Eain1 in Hzs2. rewrite Hag1 in GH2.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ2 _ _ cf' HC')).
    { intros ms <-. eapply gd14_av_0; first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact INA2
                                            | exact GH2 | exact Hzs2 | exact MI2 | lia ]. }
    intros c2 HA2x. destruct (ASTA_unpack RT Σ2 _ _ c2 HA2x) as (ms2 & -> & HA2). clear HA2x.
    exact (gdA_err Σ2 (pin (fun _ => True) (cfg_model cf')) g1 s' m2 F2 fc2 j b8 b16 b24 b32 b40 b48
             _ _ _ _ _ _ _ _ _ _ _ _ _ c2 (pin_fdfs_only _ _ fdfs_only_true) (pin_mat_stable _ _ mat_stable_true) HA2
             T1 Heof1 Hfc2 CRz LVz).
Qed.

End Paths.

(** zlib 1.4: gz_decomp on an empty-read handle at GZIP (gz_fetch's GZIP arm, gz_read's direct arm). *)
Theorem gz_decomp_okA :
  gz_decomp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_decomp_stmtA, gz_contract_A, call_contract_A. intros g file Bo user Ehow Hhv Hhad HBo.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & Hc & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] Hok]. cbn in Hfile. subst file. subst a0.
  destruct (Hok g eq_refl) as [Hgok _].
  assert (Hhad' : 0 <= s_aout (g_strm g) < 2 ^ 31).
  { pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Ha _] & _).
    lia. }
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply (gdA_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Bo user Σ);
    first [ exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
          | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hhv | exact Ehow | exact Hhad' | exact HBo
          | exact HA8 | exact HAlo | exact Hc | exact Hfd | exact Hms | exact Hfc | exact HA ].
Qed.

End Main.
