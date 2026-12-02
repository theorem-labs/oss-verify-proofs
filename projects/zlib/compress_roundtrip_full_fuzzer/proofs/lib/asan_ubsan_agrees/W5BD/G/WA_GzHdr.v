(* W5BD clone (                         ,                       ): W5BR/G/WA_GzHdr.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* B twin (mmap-port           ,                        , cut before `(** ** The machine arms *)`, 1 Requires dropped): from WA_GzHdr.v md5                                  *)
(* W5AR geo mover (mmap-port           ): W5B/GzWA/WA_GzHdr.v md5                                  *)
(* w5a-carry (            ): GzWA/WA_GzHdr.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 052511e3a5656653af290a6174924c2b *)
(** * GzWA.WA_GzHdr: deflate()'s GZIP_STATE arm on gzio_fuzzer's ASan image, gzhead = Z_NULL (gzio P2a), part 1

    In tier 1's split (A.Zg_defl_hdrA / A.Zg_defl_hdr2A), over two files.  Here: the model, the continuations, and
    [defl_gzhdr1G], from the status chain's first test (ZA_DEFL_CHAIN, status 57) through
    strm->adler = crc32(0, Z_NULL, 0) and the header's first eight bytes 1f 8b 08 00 00 00 00 00 to the XFL code
    (       , [DKGZ2]).  WA_GzHdr2 has the rest: XFL, OS_CODE, status = BUSY_STATE and the call of flush_pending
    ([DKFPGZ], return address        ), the arm from that return ([DKFRGZ]: pending <> 0 returns Z_OK with
    last_flush = -1, pending = 0 falls through the EXTRA / NAME / COMMENT / HCRC tests to the blocks), the whole arm
    [defl_gzhdrG], and the call between ([cut_fpGZ]).  The model is the plain proof's (GzW.DeflGzHdr): [gzhdr_st]
    is Deflate.deflate_gzip_header's state, flat ([gzip_header_eq]).

    The chain entry keeps s8 / s9 (pending's address and shadow) as tier 1's dispatch ([DKB]) has them: the arm
    writes pending through them, where tier 1's [DKC] has dropped them. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzCrcA.CrcA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** ** The model (GzW.DeflGzHdr's, restated over this tree's Z models) *)

(** the XFL header byte *)
Definition gz_xfl (s : deflate_state) : Z :=
  if ds_level s =? 9 then 2
  else if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 4 else 0.

Definition gzhdr_chain (s : deflate_state) : deflate_state :=
  let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
  let s := put_byte s 31 in
  let s := put_byte s 139 in
  let s := put_byte s 8 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s (gz_xfl s) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.

(** the same, flat: four field updates *)
Definition gzhdr_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl s)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE).

Definition gzhdr_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzhdr_pb s))
                          (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
             BUSY_STATE.

Lemma gzhdr_chain_st : forall s, gzhdr_chain s = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_header_eq : forall s,
  deflate_gzip_header s =
  (let s5 := flush_pending (gzhdr_st s) in
   if negb (ds_pending s5 =? 0) then (set_last_flush s5 (-1), Some Z_OK) else (s5, None)).
Proof.
  intros s. rewrite <- gzhdr_chain_st.
  unfold deflate_gzip_header, gzhdr_chain, gz_xfl. cbv zeta. reflexivity.
Qed.

(** The machine arm is walked in two halves, split before XFL (       ): [gzh8_st] is the state after adler = 0 and
    the first eight bytes; [gzhdr2_st] adds XFL, OS_CODE and BUSY_STATE to any state. *)
Definition gzh8_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0).

Definition gzh8_st (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzh8_pb s))
              (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).

Definition gzhdr2_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (gz_xfl s)))
                                                       (ds_pending s + 1) (wrap8 OS_CODE)))
                          (ds_pending s + 1 + 1))
             BUSY_STATE.

Lemma gzhdr2_gzh8 : forall s, gzhdr2_st (gzh8_st s) = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.
