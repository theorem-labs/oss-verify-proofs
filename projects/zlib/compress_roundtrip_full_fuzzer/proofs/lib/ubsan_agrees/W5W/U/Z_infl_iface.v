(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Z_infl_iface.v md5                                  over W5R/P/Z_infl_iface.v) on W5V/U/Z_infl_iface.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* W5V (                  , the UBSan bridge): copy of                      md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Z_infl_iface.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState Inftrees ItableModel RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_INFLATE_TABLE : Z := (symaddr Symbols.Ubsan.s_inflate_table).
Definition Z_ITABLE_STACK : Z := 512.

Definition ity_code (ty : codetype) : Z := match ty with CODES => 0 | LENS => 1 | DISTS => 2 end.

Definition it_bits_get (dsel : bool) (s : inflate_state) : Z := if dsel then is_distbits s else is_lenbits s.
Definition it_bits_set (dsel : bool) (s : inflate_state) (v : Z) : inflate_state := if dsel then iset_distbits s v else iset_lenbits s v.

Definition it_result (ty : codetype) (dsel : bool) (lens_ofs codes : Z) (s : inflate_state) : Z * inflate_state :=
  let '(ret, tbl, next, bits, work) :=
    inflate_table ty (is_lens s) lens_ofs codes (is_codes s) (is_next s) (it_bits_get dsel s) (is_work s) in
  (ret, iset_work (it_bits_set dsel (iset_next (iset_codes s tbl) next) bits) work).

Definition inflate_table_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : ilay) (s : inflate_state) (ty : codetype) (dsel : bool) (lens_ofs codes lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (il_As L, il_As L + ZI_SIZE)] m m'
         (wmono usegs m m') (mem_inv usegs m'))
       (stk usegs m' lo (bv_unsigned sp) /\
        ReturnFrame.table (IST m' L) a0 (it_result ty dsel lens_ofs codes s)).

(* 1.4 (unit-d's inflate_table template): the code-count bound each caller knows. 1.4's lext[29] differs from the
   model's, and 1.4 passes NULL base / extra for CODES, so the walk needs every symbol below 286 (LENS) and below 19
   (CODES). *)
Definition it_codes_ok (ty : codetype) (codes : Z) : Prop :=
  match ty with CODES => codes <= 19 | LENS => codes <= 286 | DISTS => True end.

Definition inflate_table_stmt : Prop :=
  forall (L : ilay) (s : inflate_state) (ty : codetype) (dsel : bool) (lens_ofs codes lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  IST m L s -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_ITABLE_STACK -> il_As L + ZI_SIZE <= lo ->
  (is_window_blk s <> None -> il_Aw L + iwsz s <= lo) ->   (* [N4] was ZI_WIN *)
  0 <= lens_ofs -> 0 <= codes -> lens_ofs + codes <= 320 -> 0 <= is_next s <= 1444 -> 0 <= it_bits_get dsel s <= 15 ->
  it_safe ty (is_lens s) lens_ofs codes (is_codes s) (is_next s) (it_bits_get dsel s) (is_work s) = true ->

  ATY s ->
  (forall i, 0 <= i < codes -> arr_get (is_lens s) (lens_ofs + i) <= 15) ->
  it_codes_ok ty codes ->
  a0 = wz (ity_code ty) -> a1 = wz (il_As L + 168 + 2 * lens_ofs) -> a2 = wz codes -> a3 = wz (il_As L + 160) ->
  a4 = wz (il_As L + (if dsel then 140 else 136)) -> a5 = wz (il_As L + 808) ->
  evt usegs (inflate_table_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s ty dsel lens_ofs codes lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_INFLATE_TABLE) fc None m (seg_rom usegs)).
