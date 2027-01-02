(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* unit-d            c2fam at 1.4 (                ): rt14v9f's 1.4 text (md5                                 ) + my c2fam edits (three-way merge over the 1.3.1 W5P carry w5/v9), conflicts resolved by hand. *)
(* unit-d            (           the compress2 family into live): the empty source; live's compress2 contract (                ). *)
(* unit-d            ((a) destLen = 0) by                   from md5                                   + u2_rc0, uncompress2Mr0, u2_rcsr0, runcompress2_post0, runcompress2_stmt0. *)
(* w5-carry r2 (unit-d): P/Zc_iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 6d8c6a8a274d33ad5c2d95d874994318 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Progress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Private
  Contracts.Stream.Buffers Contracts.Stream.Segment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiL
  ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC
  ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.F_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Exit_cb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Printf_wfile.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

(* w5-carry: psegs is the header's Local Notation (the round-trip image) *)
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Definition ZC_COMPRESS2 : Z := (symaddr Symbols.Plain.s_compress2).
Definition ZC_UNCOMPRESS2 : Z := (symaddr Symbols.Plain.s_uncompress2_z).  (* 1.4: uncompress calls uncompress2_z (uncompr.c); uncompress2 itself is not in this binary *)
(** c2fam at 1.4: uncompress2 itself, the 48-byte wrapper over uncompress2_z the harness calls *)
Definition ZC_UNCOMPRESS2W : Z := (symaddr Symbols.Plain.s_uncompress2).
Definition ZC_UNCOMPRESS : Z := (symaddr (Symbols.Plain.s_build_tree + 0x60c)%Z).

Definition RC_MALLOC : Z := (symaddr Symbols.Plain.s_default_malloc).
Definition RC_FREE : Z := (symaddr Symbols.Plain.s_free).
Definition RC_MEMCPY : Z := (symaddr Symbols.Plain.s_memcpy).
Definition RC_EXIT : Z := (symaddr Symbols.Plain.s_exit).

Definition A_MAGIC5 : Z := (symaddr Symbols.Plain.s_crc_table).

Definition ZHC_DATA : Z := ZH_STATICS.
Definition ZHC_DATALEN : Z := ZH_STATICS + 8.

Definition ZC_WRAP_STACK : Z := 176 + Z_INFLATE_STACK.
Definition ZC_UNC_STACK : Z := 32 + ZC_WRAP_STACK.  (* 1.4: uncompress's frame is 32 bytes (1.3.1: 16) *)
(** c2fam at 1.4: uncompress2 at its 48-byte wrapper         over uncompress2_z (proved at ZC_WRAP_STACK) *)
Definition ZC_U2W_STACK : Z := 48 + ZC_WRAP_STACK.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.

Definition zhc_statics (m : mem) (D n : Z) : Prop := rw_cells psegs m ZH_STATICS [C8 (wz D); C8 (wz n)].

Definition REXIT_LOCK : Z := (symaddr Symbols.Plain.s_exit_exit_lock).
Definition xcb_cells (m : mem) : Prop :=
  exists (td0 td1 td2 td3 : word) (t : Z),
    rw_cells psegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] /\ 0 < t < 4194304
    /\ rw_cells psegs m REXIT_LOCK [C4 (Z_to_bv 64 0)].
Definition xcb_addr (a : Z) : Prop := (RTD <= a < RTD + 36) \/ (REXIT_LOCK <= a < REXIT_LOCK + 4).

Definition got_stdout_cells (m : mem) : Prop :=
  rw_cells psegs m RGOT_STDOUTP [C8 (Z_to_bv 64 RSTDOUTP)] /\ rw_cells psegs m RSTDOUTP [C8 (Z_to_bv 64 RSTDOUT)].

Definition dsc_tin (ds : DSC zc) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition dsc_tout (ds : DSC zc) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).

Section Api.
Variable R : zreps.

Definition deflateInit_postC (lv : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ match r with
       | Some b => exists As Aw Ap Ah Ab,
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Progress.start
             (fun i a _ o n _ => rw_cells psegs m' S (zs_pub i a 0 o n 0 p1 p2))
             (Private.direct in_block (zr_d R) psegs (zr_d_frame R) S (blk5_blocks b As Aw Ap Ah Ab) (dc_init zc lv)) m'
             ni ai (dsc_tin (dc_init zc lv)) no ao (dsc_tout (dc_init zc lv)) true
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells psegs m' S) CB
       end.

Definition deflateInit_stmtC (lv : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint lv -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM psegs (deflate_initC lops zc) s
        (deflateInit_postC lv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom psegs)).

Definition deflate_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', consumed, bs, rc) := dc_deflate zc inp ds ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (NO, NO + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
    /\ 0 <= dsc_tin ds' <= dsc_tin ds + zlength inp /\ 0 <= dsc_tout ds' <= dsc_tout ds + ao
    /\ Segment.push
          (fun i a t o b z => rw_cells psegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.direct in_block (zr_d R) psegs (zr_d_frame R) S LBz ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsc_tin ds') (dsc_tout ds')
          (fun xs => u8arr psegs m' NO (to_bytes xs)) zstore oldc bs.

Definition deflate_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S NI NO : Z) (LBz : list block) (inp oldc : list Z) (ds : DSC zc) (ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells psegs m S (zs_pub NI (zlength inp) (dsc_tin ds) NO ao (dsc_tout ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at psegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> NI + zlength inp < 2^63 ->
  u8arr psegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> NO + ao < 2^63 ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsc_tin ds -> dsc_tin ds + zlength inp < 2^63 -> 0 <= dsc_tout ds -> dsc_tout ds + ao < 2^63 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->

  NO + ao <= lo -> NI + zlength inp <= lo -> (NO + ao <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= NO) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NO \/ NO + ao <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= NI \/ NI + zlength inp <= blk_addr b) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zl_statics m ->
  strm_in_frame sp S B -> stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv psegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt psegs (deflate_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S NI NO LBz inp oldc ds ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom psegs)).

Definition deflateEnd_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ds : DSC zc) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint (dc_end zc ds)
    /\ Buffers.released (rw_cells psegs m' S) CB.

Definition deflateEnd_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DSC zc)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5_blocks b As Aw Ap Ah Ab) ds ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM psegs (deflate_endC lops b) s
        (deflateEnd_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ds lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom psegs)).

Definition inflateEnd_postX (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ Segment.close_input (rw_cells psegs m' S) CB (zs_pub ni ai ti no ao to p1 p2).

Definition inflateEnd_stmtX : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells psegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM psegs (bind lops (lib_free lops w) (fun _ => lib_free lops (Some sp_))) s
        (inflateEnd_postX ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai ti no ao to p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom psegs)).

Definition zlib_okC : Prop :=
  (forall lv, -1 <= lv <= 9 -> deflateInit_stmtC lv) /\ deflate_stmtC /\ deflateEnd_stmtC
  /\ inflateInit_stmt R /\ inflate_stmtG R /\ inflateEnd_stmtX.
End Api.

(** W5 M2-callees (d), unit-d             compress2 with its return code in the result, (code, bytes, length):
    deflateInit's allocation failed: (Z_MEM_ERROR, [], 0); else c2_pure's own code, bytes and length. It is
    ZTargetC.compress2M with the code kept, so a caller's model that returns compress2's code (M1's rzc_spec)
    relates to it result for result. (This replaces (e)'s form, which kept compress2M and an existential code.) *)
Definition compress2Mr (N : Z) (src : list Z) (level : Z) : M PState (Z * list Z * Z) :=
  bind lops (deflate_initC lops zc) (fun r =>
  match r with
  | None => ret lops (Z_MEM_ERROR, [], 0)
  | Some blk =>
      match c2_pure zc N src level with
      | None => unreachable lops
      | Some (out, tout, e) => bind lops (deflate_endC lops blk) (fun _ => ret lops (e, out, tout))
      end
  end).

(** the result is the allocation failure's, or c2_pure's *)
Definition c2_rcr (cl : Z) (src : list Z) (lv : Z) (r : Z * list Z * Z) : Prop :=
  r = (Z_MEM_ERROR, [], 0) \/ c2_pure zc cl src lv = Some (snd (fst r), snd r, fst (fst r)).

Definition rcompress2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (C cl PL : Z) (oldc src : list Z) (lv : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(C, C + cl); (PL, PL + 8)] fc'
    /\ a0 = wint (fst (fst r))
    /\ Codec.packed Codec.Writable (seg_rom psegs) psegs zstore m' C oldc (snd (fst r)) (snd r) cl
       (rw_cells psegs m' PL [C8 (wz (snd r))]
    /\ c2_rcr cl src lv r).

Definition rcompress2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (cp : bptr) (C cl PL NI n lv : Z) (oldc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (cp, C, cl) LB -> u8arr psegs m C (to_bytes oldc) -> zlength oldc = cl ->
  rw_cells psegs m PL [C8 (wz cl)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  bytes_at psegs m NI (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> zlength src = n ->
  ((n = 0 /\ (symaddr (Symbols.Plain.s_memcpy + 0x390)%Z) <= NI < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z)) \/ exists b, In b LB /\ blk_addr b <= NI /\ NI + n <= blk_addr b + blk_size b) ->
  (NI + n <= C \/ C + cl <= NI) ->
  0 <= n <= 268435456 -> cl = zc_bound zc n -> -1 <= lv <= 9 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv ->
  implM psegs (compress2Mr cl src lv) s
        (rcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB C cl PL oldc src lv lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_COMPRESS2) fc None m (seg_rom psegs)).

(** W5 M2-callees (e), unit-d             uncompress2's code and the source length it writes back, in the model's
    terms. inflateInit's allocation failed: Z_MEM_ERROR, nothing written ([r] is ([], 0)) and *sourceLen unchanged;
    else the loop's last state [x] and code [err]: the model's u2_rc, and *sourceLen = slen0 - avail_in (uncompress2's
    `*sourceLen -= len + stream.avail_in` with len = 0 here), wrapped as the machine stores it; [x, err] is the pure
    loop's own end unless a window allocation was refused (err = Z_MEM_ERROR). *)
Definition u2_slen_out (slen0 : Z) (x : u2L zc) : Z := (slen0 - (u2_ain zc x mod 2 ^ 32)) mod 2 ^ 64.

(** c2fam at 1.4: uncompress2_z's return code as the machine computes it: `err == Z_BUF_ERROR && len + avail_in == 0`
    tests the 64-bit sum of len and the 32-bit avail_in (ZHarnessC.u2_rc tests the model's len + ain; the two agree
    when 0 <= ain < 2^32) *)
Definition u2_rcm (x : u2L zc) (err : Z) : Z :=
  if err =? Z_STREAM_END then Z_OK
  else if err =? Z_NEED_DICT then Z_DATA_ERROR
  else if (err =? Z_BUF_ERROR) && ((u2_len zc x + u2_ain zc x mod 2 ^ 32) mod 2 ^ 64 =? 0) then Z_DATA_ERROR
  else err.

(** W5 M2-callees (d), unit-d             uncompress2 with its code and the source length it writes back in the
    result, (code, bytes, *destLen, *sourceLen): ZTargetC.uncompress2M with those kept (slen0 = the *sourceLen it is
    called with), so a caller's model that returns them (M1's rzc_spec) relates to it result for result. *)
Definition uncompress2Mr (dlen : Z) (src : list Z) (slen0 : Z) : M PState (Z * list Z * Z * Z) :=
  bind lops (lib_malloc lops (zc_isize zc)) (fun s =>
  match s with
  | None => ret lops (Z_MEM_ERROR, [], dlen, slen0)
  | Some sp =>
      bind lops (u2_loopM lops zc (Z.to_nat (U2_FUEL dlen (zlength src))) (u2_x0 zc dlen src) None) (fun r =>
      let '(xe, w) := r in
      let '(x, err) := xe in
      let '(out, tout, rc) := u2_result zc dlen x err in
      bind lops (lib_free lops w) (fun _ => bind lops (lib_free lops (Some sp)) (fun _ =>
      ret lops (u2_rcm x err, out, tout, u2_slen_out slen0 x))))
  end).

(** the result is inflateInit's allocation failure's, or the loop's last state [x] and code [err], where [x, err] is
    the pure loop's own end unless a window allocation was refused (err = Z_MEM_ERROR) *)
Definition u2_rcsr (dlen : Z) (src : list Z) (slen0 : Z) (r : Z * list Z * Z * Z) : Prop :=
  r = (Z_MEM_ERROR, [], dlen, slen0)
  \/ (exists x err, r = (u2_rcm x err, rev_append (u2_orev zc x) [], dlen - (u2_left zc x + u2_aout zc x), u2_slen_out slen0 x)
        /\ (err = Z_MEM_ERROR \/ u2_loop zc dlen src = Some (x, err))).

Definition runcompress2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL PS : Z) (uc src : list Z) (slen0 : Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z * list Z * Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => let '(rc, out, tout, slen') := r in
    exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] fc'
    /\ a0 = wint rc
    /\ Codec.expanded Codec.Writable (seg_rom psegs) psegs zstore m' U uc out tout dlen
       (rw_cells psegs m' PL [C8 (wz tout)]
    /\ rw_cells psegs m' PS [C8 (wz slen')]
    /\ u2_rcsr dlen src slen0 r).

Definition runcompress2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U kU dlen PL C cl slen PS : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, kU) LB -> dlen <= kU -> u8arr psegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells psegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  rw_cells psegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  up <> cpS ->
  0 <= dlen <= 268435456 -> cl <= 1073741824 ->
  lo <= bv_unsigned sp - ZC_WRAP_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM psegs (uncompress2Mr dlen src slen) s
        (runcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc src slen lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2) fc None m (seg_rom psegs)).

Definition runcompress_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (U dlen PL : Z) (uc : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : list Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (rc : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(U, U + dlen); (PL, PL + 8)] fc'
    /\ a0 = wint rc
    /\ u8arr psegs m' U (to_bytes (zstore uc 0 (fst r)))
    /\ zlength (fst r) <= dlen /\ 0 <= snd r < 2^64
    /\ rw_cells psegs m' PL [C8 (wz (snd r))].

Definition runcompress_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U dlen PL C cl slen : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, dlen) LB -> u8arr psegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells psegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  up <> cpS ->
  0 < dlen <= zc_bound zc (ZC_MAX - 3) -> cl <= zc_bound zc (ZC_MAX - 3) ->
  lo <= bv_unsigned sp - ZC_UNC_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz slen ->
  implM psegs (uncompress2M lops zc dlen src) s
        (runcompress_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL uc lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS) fc None m (seg_rom psegs)).

Definition rfuzz_oneC_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  stdout_file m (ps_so s) -> adp_cells_cb m -> xcb_cells m ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM psegs (fuzz_oneC lops (@Target.err_pieces PState) (Target.cb_exit ps_so set_so_ps) zc d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ) fc None m (seg_rom psegs)).

Lemma xcb_cells_agree : forall (P : Z -> Prop) m m', agree_on P m m' -> (forall a, xcb_addr a -> P a) -> xcb_cells m -> xcb_cells m'.
Proof.
  intros P m m' AG HP (td0 & td1 & td2 & td3 & t & X1 & Ht & X2). exists td0, td1, td2, td3, t.
  split; [eapply rw_cells_agree; [exact AG| exact X1| intros a Ha; cbn in Ha; apply HP; unfold xcb_addr; lia]|]. split; [exact Ht|].
  eapply rw_cells_agree; [exact AG| exact X2| intros a Ha; cbn in Ha; apply HP; unfold xcb_addr; lia].
Qed.

Definition rtarget_run_stmtC : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z)
         (errv : word),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at psegs m A (to_bytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m rr_guard ->
  stdout_file m (ps_so s) -> xcb_cells m ->
  rdrv_statics m -> rw_cells psegs m RGOT_LLVMINIT [C8 (wz 0)] ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - RTARGET_RUN_STACK ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv psegs m -> frm0 fc ->
  bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM psegs (run (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6 + L)) content)) s
        (rtarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB B lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz RTARGET_RUN) fc None m (seg_rom psegs)).

(** c2fam at 1.4: the two uncompress2 statements at the wrapper (the harness's callee pc and stack) *)
Definition runcompress2_stmtW : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (up cpS : bptr) (U kU dlen PL C cl slen PS : Z) (uc comprc src : list Z) (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  In (up, U, kU) LB -> dlen <= kU -> u8arr psegs m U (to_bytes uc) -> zlength uc = dlen ->
  rw_cells psegs m PL [C8 (wz dlen)] -> bv_unsigned sp <= PL -> PL + 8 <= B -> PL mod 8 = 0 ->
  In (cpS, C, cl) LB -> u8arr psegs m C (to_bytes comprc) -> zlength comprc = cl -> Forall (fun c => 0 <= c < 256) comprc ->
  0 <= slen <= cl -> ztake slen comprc = src ->
  rw_cells psegs m PS [C8 (wz slen)] -> bv_unsigned sp <= PS -> PS + 8 <= B -> PS mod 8 = 0 ->
  (PL + 8 <= PS \/ PS + 8 <= PL) ->
  up <> cpS ->
  0 <= dlen <= 268435456 -> cl <= 1073741824 ->
  lo <= bv_unsigned sp - ZC_U2W_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS ->
  implM psegs (uncompress2Mr dlen src slen) s
        (runcompress2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc src slen lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz ZC_UNCOMPRESS2W) fc None m (seg_rom psegs)).

End WithCeiling0.
