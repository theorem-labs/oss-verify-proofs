(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_bkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.
(* a shadow check: addi / srli / add / lb(u), then bnez (not taken) *)
Local Ltac ir_chk := zstep; zstep; zstep; zstep; zstep; bf.

(** the 13 saves of inflateReset's frame, at sp - 144 + 40 .. sp - 144 + 136 *)
Definition irgb_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the state after inflateReset's own writes: wrap := reqwrap; wsize = whave = wnext = 0; total = 0
    (the same definition as F's in A/Zg_iresetGA.v; model only; here so that no B text imports an A walk) *)
Definition irg_s1 (s : inflate_state) : inflate_state :=
  iset_total (iset_wnext (iset_whave (iset_wsize (iset_wrap s (is_reqwrap s)) 0) 0) 0) 0.

(** inflateResetKeep's writes (the same definition as F's in A/Zg_iresetGA.v) *)
Definition irg_keep (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax
    (iset_flags (iset_havedict (iset_last (iset_mode s HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

(** the private half of the z_stream (strm + 48 ..) with msg = NULL and data_type = 0 *)
Definition irgb_priv0 (L : ilay) (adler : Z) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz 0); C8 (wz (il_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz 0); CB 4 p3; C8 (wz adler); C8 resv].

(** the write set *)
Definition irgb_W (L : ilay) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)].

(* inflateResetKeep's tail, from 0x9cf5c (the shadow check of &state->mode) to inflateReset's `ret`: the same text
   for both arms of `if (state->wrap)` *)
Local Ltac irg_tail FR ST sp :=
  (* lb a0,0(a4) ; bnez *)
  zstep; zstep; bf;
  (* mode = HEAD; last = 0; havedict = 0; flags = -1; dmax = 32768; head = NULL; hold = 0; bits = 0 *)
  zstep; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; lstep;
  ir_chk; lstep;
  ir_chk; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; lstep;
  ir_chk; lstep;
  ir_chk; lstep;
  (* lencode = distcode = next = codes *)
  ir_chk; zstep; zstep; lstep;
  zstep; zstep; zstep; zstep; bf; lstep;
  ir_chk; zstep; zstep; zstep; lstep;
  (* sane = 1; back = -1 *)
  zstep; zstep; zstep; zstep; bf; zstep; lstep;
  ir_chk; zstep; zstep; lstep;
  (* return Z_OK: a0 = 0, the 13 restores, the frame, ret *)
  zstep;
  do 13 zstep;
  zstep;
  release_frame FR ST (bv_unsigned sp);
  zstep;
  try (replace (bv_unsigned sp + -144 + 144) with (bv_unsigned sp) by lia); try rewrite Z_to_bv_bv_unsigned.

Lemma iresetG_wB : forall (lo : Z) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 pad : list byte) (dt resv : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> is_wbits s = is_reqbits s -> 0 <= is_reqbits s < 2^31 -> 0 <= is_reqwrap s < 2^31 ->
  stk bsegs m lo (bv_unsigned sp) -> lo + 144 <= bv_unsigned sp -> 0x7fff7f800000 <= lo -> bv_unsigned sp + 16 <= 2^47 ->
  isy_shb_cells m -> mem_inv bsegs m -> As + 7176 <= lo -> (bv_unsigned sp <= S \/ S + 112 <= lo) ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) -> (S + 112 <= shad As \/ shad As + 897 <= S) ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> rw_cells bsegs m (As + 7160) (isT_cells s pad) -> zsh bsegs m As 897 ->
  evt bsegs (fun ms => exists (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (wz 0) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
              F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch (irgb_W L lo (bv_unsigned sp)) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ rw_cells bsegs m' S (zs_pub ni ai 0 no ao 0 p1 p2
                               ++ irgb_priv0 L (if is_reqwrap s =? 0 then adler else Z.land (is_reqwrap s) 1) p3 resv)
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ rw_cells bsegs m' As (isA_cells haII L (irg_keep (irg_s1 s)))
      /\ rw_cells bsegs m' (As + 7160) (isT_cells (irg_keep (irg_s1 s)) pad))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ISY_IRESET) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY MR WB RBR RWR ST LOSP LOS SPH CC MI AsLO SSP SAA SAS CELLS ZS GA GT ZA.
  unfold ISY_IRESET, irgb_W, irgb_saved in *. unfold HEAD, SYNC in MR.
  destruct CC as (G1 & G2). unfold ISY_GOT_SHB, ISY_SHB_VAR in G1, G2.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof ST as (STa & STb & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. pose proof (shad_range (il_As L) ltac:(lia)) as SRA. unfold K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (eq_refl : SHB = 2147450880) as ESHB.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT_cells in GT.
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame and the 13 saves *)
  zstep. do 13 lstep.
  (* li s0,-2 ; beqz a0 (strm is not NULL) ; and a1,a0,7 ; bnez a1 (UBSan: strm aligned) *)
  zstep. zstep. bf. zstep. al8 (il_S L). zstep. bf.
  (* the shadow base (GOT): auipc a1 ; ld a1,-1600(a1) ; ld s7,0(a1) *)
  zstep. lstep. lstep.
  (* inflateStateCheck: zalloc, zfree, state *)
  ir_chk. zstep. zstep. bf.
  ir_chk. zstep. zstep. bf.
  ir_chk. zstep. zstep. bf.
  (* UBSan: and a2,a1,7 ; bnez a2 (state aligned) *)
  zstep. al8 (il_As L). zstep. bf.
  (* state->strm: srl a2,a1,3 ; add ; lbu ; bnez ; ld a2,0(a1) ; bne a2,a0 *)
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* state->mode: add a1,a1,8 ; srl ; add ; lb ; bnez ; lw a1,0(a1) ; lui a2 ; add a6,a2,204 ; addw a1,a1,a6 ; li a2,32 ; bgeu a1,a2 *)
  ir_chk. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_false.
  (* lbu a1,0(s10) ; bnez ; ld s11,0(s3) ; beqz s11 (UBSan) ; and a1,s11,7 ; bnez a1 (UBSan) *)
  zstep. zstep. bf. zstep. zstep. bf. zstep. al8 (il_As L). zstep. bf.
  (* inflateReset: the window bits compare (wbits == reqbits: no free) *)
  ir_chk.
  zstep. zstep. zstep. zstep. zstep. rewrite (sx32_wz (is_wbits s)) by lia. zstep. bf.
  zstep. rewrite (sx32_wz (is_reqbits s)) by lia. zstep. br_true.
  (* wrap = reqwrap; wsize = whave = wnext = 0 *)
  ir_chk. zstep. zstep. zstep. zstep. zstep. rewrite (sx32_wz (is_reqwrap s)) by lia. zstep. bf. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. zstep. bf. zstep. zstep. bf.
  zstep. al8 (il_As L). zstep. bf.
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  ir_chk. zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_false.
  (* state->total = 0; strm->total_out = 0; strm->total_in = 0; strm->msg = NULL; strm->data_type = 0 *)
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  ir_chk. lstep.
  (* if (state->wrap) strm->adler = state->wrap & 1 *)
  ir_chk. zstep. rewrite (zx32_wz (is_reqwrap s)) by lia. zstep. br_cases K.
  - (* wrap = 0: no adler store *)
    irg_tail FR ST sp.
    replace (il_As L + 1384) with (il_As L + 1384 + 4 * 0) in GA by lia.
    apply evt_done. do 15 eexists. split; [first [reflexivity | zreg_eq]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split.
    { unfold zs_pub, irgb_priv0. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE.
      replace (is_reqwrap s =? 0) with true by (symmetry; apply Z.eqb_eq; lia). exact CELLS. }
    split; [exact ZS|]. split; [exact ZA|].
    split; [unfold isA_cells, irg_keep, irg_s1; exact GA| unfold isT_cells, irg_keep, irg_s1; exact GT].
  - (* wrap <> 0: add a0,a0,96 ; srl ; add ; lbu ; bnez ; and a3,a3,1 ; sd a3,0(a0) (adler := wrap & 1) *)
    ir_chk. zstep. rewrite ?unsigned_lit by lia. lstep.
    irg_tail FR ST sp.
    replace (il_As L + 1384) with (il_As L + 1384 + 4 * 0) in GA by lia.
    apply evt_done. do 15 eexists. split; [first [reflexivity | zreg_eq]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split.
    { unfold zs_pub, irgb_priv0. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE.
      replace (is_reqwrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). exact CELLS. }
    split; [exact ZS|]. split; [exact ZA|].
    split; [unfold isA_cells, irg_keep, irg_s1; exact GA| unfold isT_cells, irg_keep, irg_s1; exact GT].
Qed.
