(*                    the zlib 1.4 edition (          s3, by the LL1q rule: no citer, nothing deleted in 1.3.1).
   LEFT OUT here, the 1.3.1 check-fail print path, which the 1.4 round-trip binary no longer has (every check branches
   to                      , musl abort; RtImageU.rtu_abort;                /       ): the Definitions
   ZC_CHECK_FAILED, ZC_CK1_RA, ZC_CK2_RA, A_CK_FMT, A_CK_EXPR1, A_CK_EXPR2, A_CK_FILE, A_CK_FUNC, ck_expr_addr, ck_line,
   ZC_CKFAIL_STACK, and the statement rcheck_failed_stmt.  xcb_cells_agree is proved by tactics (its KReplay record's
   constant table named rcheck_failed_stmt), so the record and the KReplay Require are gone too.  No abort-path
   statement is written until something needs one. *)
(* w5u-carry (       ): U/Zc_iface.v, source md5                                  *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* reloc-w5rtu 7f90368570ca193d22fd534313c235d9 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Progress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require ZIface ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.F_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit_cb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_wfile.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Driver_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Drv_kit.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* w5u-carry: usegs is the header's Local Notation (the round trip's UBSan image) *)
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Definition ZC_COMPRESS2 : Z := (symaddr Symbols.Ubsan.s_compress2).
(* zlib 1.4 (                      ): uncompress2 is a 48-byte wrapper (       ) over uncompress2_z (       ) *)
Definition ZC_UNCOMPRESS2 : Z := (symaddr Symbols.Ubsan.s_uncompress2_z).
Definition ZC_UNCOMPRESS2W : Z := (symaddr Symbols.Ubsan.s_uncompress2).
Definition ZC_UNCOMPRESS : Z := (symaddr (Symbols.Ubsan.s_compress_block + 0x840)%Z).

Definition RC_MALLOC : Z := (symaddr Symbols.Ubsan.s_default_malloc).
Definition RC_FREE : Z := (symaddr Symbols.Ubsan.s_free).
Definition RC_MEMCPY : Z := (symaddr Symbols.Ubsan.s_memcpy).
Definition RC_EXIT : Z := (symaddr Symbols.Ubsan.s_exit).


Definition A_MAGIC5 : Z := (symaddr Symbols.Ubsan.s_crc_table).


Definition ZHC_DATA : Z := ZH_STATICS.
Definition ZHC_DATALEN : Z := ZH_STATICS + 8.

Definition ZC_WRAP_STACK : Z := 176 + Z_INFLATE_STACK.
Definition ZC_UNC_STACK : Z := 32 + ZC_WRAP_STACK.  (* 1.4: uncompress's frame is 32 bytes (1.3.1: 16) *)
(** 1.4: uncompress2 at its 48-byte wrapper over uncompress2_z (proved at ZC_WRAP_STACK) *)
Definition ZC_U2W_STACK : Z := 48 + ZC_WRAP_STACK.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.

Definition zhc_statics (m : mem) (D n : Z) : Prop := rw_cells usegs m ZH_STATICS [C8 (wz D); C8 (wz n)].

Definition REXIT_LOCK : Z := (symaddr Symbols.Ubsan.s_exit_exit_lock).
Definition xcb_cells (m : mem) : Prop :=
  exists (td0 td1 td2 td3 : word) (t : Z),
    rw_cells usegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] /\ 0 < t < 4194304
    /\ rw_cells usegs m REXIT_LOCK [C4 (Z_to_bv 64 0)].
Definition xcb_addr (a : Z) : Prop := (RTD <= a < RTD + 36) \/ (REXIT_LOCK <= a < REXIT_LOCK + 4).

Definition got_stdout_cells (m : mem) : Prop :=
  rw_cells usegs m RGOT_STDOUTP [C8 (Z_to_bv 64 RSTDOUTP)] /\ rw_cells usegs m RSTDOUTP [C8 (Z_to_bv 64 RSTDOUT)].

Definition dsc_tin (ds : DSC zc) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition dsc_tout (ds : DSC zc) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).

Section Api.
Variable R : zreps.

Definition deflateInit_postC (lv : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ match r with
       | Some b => exists As Aw Ap Ah Ab,
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Progress.start
             (fun i a _ o n _ => rw_cells usegs m' S (zs_pub i a 0 o n 0 p1 p2))
             (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S (blk5_blocks b As Aw Ap Ah Ab) (dc_init zc lv)) m'
             ni ai (dsc_tin (dc_init zc lv)) no ao (dsc_tout (dc_init zc lv)) true
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells usegs m' S) CB
       end.

Definition deflateInit_stmtC (lv : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lv -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM usegs (deflate_initC lops zc) s
        (deflateInit_postC lv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom usegs)).

Definition deflate_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', consumed, bs, rc) := dc_deflate zc inp ds ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (NO, NO + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
    /\ 0 <= dsc_tin ds' <= dsc_tin ds + zlength inp /\ 0 <= dsc_tout ds' <= dsc_tout ds + ao
    /\ Segment.push
          (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S LBz ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsc_tin ds') (dsc_tout ds')
          (fun xs => u8arr usegs m' NO (to_bytes xs)) zstore oldc bs.

Definition deflate_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells usegs m S (zs_pub NI (zlength inp) (dsc_tin ds) NO ao (dsc_tout ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at usegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> NI + zlength inp < 2^63 ->
  u8arr usegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> NO + ao < 2^63 ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsc_tin ds -> dsc_tin ds + zlength inp < 2^63 -> 0 <= dsc_tout ds -> dsc_tout ds + ao < 2^63 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->

  NO + ao <= lo -> NI + zlength inp <= lo -> (NO + ao <= 0x10000 \/ 0x40000 <= NO) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NO \/ NO + ao <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NI \/ NI + zlength inp <= blk_addr b) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt usegs (deflate_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S NI NO LBz inp oldc ds ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom usegs)).

Definition deflateEnd_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ds : DSC zc) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint (dc_end zc ds)
    /\ Buffers.released (rw_cells usegs m' S) CB.

Definition deflateEnd_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DSC zc)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5_blocks b As Aw Ap Ah Ab) ds ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (deflate_endC lops b) s
        (deflateEnd_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ds lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom usegs)).

Definition inflateEnd_postX (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ Segment.close_input (rw_cells usegs m' S) CB (zs_pub ni ai ti no ao to p1 p2).

Definition inflateEnd_stmtX : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (bind lops (lib_free lops w) (fun _ => lib_free lops (Some sp_))) s
        (inflateEnd_postX ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai ti no ao to p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom usegs)).

Definition zlib_okC : Prop :=
  (forall lv, 0 <= lv <= 9 -> deflateInit_stmtC lv) /\ deflate_stmtC /\ deflateEnd_stmtC
  /\ inflateInit_stmt R /\ inflate_stmtG R /\ inflateEnd_stmtX.
End Api.

Definition rcompress2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl PL : Z) (oldc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(C, C + cl); (PL, PL + 8)] fc'
    /\ a0 = wint rc
    /\ u8arr usegs m' C (to_bytes (zstore oldc 0 (fst r)))
    /\ snd r = zlength (fst r) /\ zlength (fst r) <= cl /\ Forall (fun c => 0 <= c < 256) (fst r)
    /\ rw_cells usegs m' PL [C8 (wz (snd r))].

Definition rcompress2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp : bptr) (C cl PL NI n lv : Z) (oldc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr usegs m C (to_bytes oldc) -> zlength oldc = cl ->
  rw_cells usegs m PL [C8 (wz cl)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  bytes_at usegs m NI (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = n ->
  (exists b, In b LB /\ blk_addr b <= NI /\ NI + n <= blk_addr b + blk_size b) ->
  (NI + n <= C \/ C + cl <= NI) ->
  ZC_MIN - 3 <= n <= ZC_MAX - 3 -> cl = zc_bound zc n -> 0 <= lv <= 9 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv ->
  implM usegs (compress2M lops zc cl src lv) s
        (rcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL oldc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_COMPRESS2) fc None m (seg_rom usegs)).

Definition runcompress2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL PS : Z) (uc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc slen' : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] fc'
    /\ a0 = wint rc
    /\ u8arr usegs m' U (to_bytes (zstore uc 0 (fst r)))
    /\ zlength (fst r) <= dlen /\ 0 <= snd r < 2^64
    /\ rw_cells usegs m' PL [C8 (wz (snd r))]
    /\ rw_cells usegs m' PS [C8 (wz slen')].

Definition runcompress2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U dlen PL C cl slen PS : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, dlen) LB -> u8arr usegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells usegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  rw_cells usegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  up <> cpS ->
  0 < dlen <= zc_bound zc (ZC_MAX - 3) -> cl <= zc_bound zc (ZC_MAX - 3) ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM usegs (uncompress2M lops zc dlen src) s
        (runcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2) fc None m (seg_rom usegs)).

Definition runcompress_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL : Z) (uc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8)] fc'
    /\ a0 = wint rc
    /\ u8arr usegs m' U (to_bytes (zstore uc 0 (fst r)))
    /\ zlength (fst r) <= dlen /\ 0 <= snd r < 2^64
    /\ rw_cells usegs m' PL [C8 (wz (snd r))].

Definition runcompress_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U dlen PL C cl slen : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, dlen) LB -> u8arr usegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells usegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  up <> cpS ->
  0 < dlen <= zc_bound zc (ZC_MAX - 3) -> cl <= zc_bound zc (ZC_MAX - 3) ->
  lo <= bv_unsigned sp - ZC_UNC_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz slen ->
  implM usegs (uncompress2M lops zc dlen src) s
        (runcompress_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL uc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS) fc None m (seg_rom usegs)).


Definition rfuzz_oneC_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  stdout_file m (ps_so s) -> adp_cells_cb m -> xcb_cells m ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM usegs (fuzz_oneC lops (@Target.err_pieces PState) (Target.cb_exit ps_so set_so_ps) zc d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ) fc None m (seg_rom usegs)).

Lemma xcb_cells_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, xcb_addr a -> P a) -> xcb_cells m -> xcb_cells m'.
Proof.
  intros P m m' AG HP (td0 & td1 & td2 & td3 & t & H1 & Ht & H2).
  exists td0, td1, td2, td3, t. split; [|split; [exact Ht|]].
  - apply (rw_cells_agree P m m' _ _ AG H1). intros a Ha. apply HP. left.
    cbv [cells_size csize] in Ha. lia.
  - apply (rw_cells_agree P m m' _ _ AG H2). intros a Ha. apply HP. right.
    cbv [cells_size csize] in Ha. lia.
Qed.

Definition rtarget_run_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at usegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so s) -> xcb_cells m ->
  rdrv_statics m -> rw_cells usegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM usegs (run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom usegs)).

End WithCeiling0.
