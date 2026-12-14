(* W5AR geo mover (mmap-port           ): W5A/GzWA/WA_GzHdr.v md5                                  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzCrcA.CrcA_wrap.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac sp_orig :=
  first [ LiaTuning.zify_prune_relevant; LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; LiaTuning.zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; Zify.zify; (xlia zchecker) | Zify.zify; (xlia zchecker) ].
Local Ltac sp_on := idtac.
Local Ltac Lia.lia ::=
  idtac;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => solve [ sp_cj ]
    | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
    | |- _ => first [ solve [ sp_cj ]
                    | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                    | sp_orig ]
    end
  else sp_orig.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ <= _ \/ _ <= _ => first [ solve [ sp_cj ] | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ =>
    first [ solve [ sp_cj ]
          | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
          | Zify.zify; xlia Lia.zchecker
          | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
            first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                  | Zify.zify; xlia Lia.zchecker ] ]
    end
  else first [ Zify.zify; xlia Lia.zchecker
             | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
               first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                     | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                     | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sub1 O :=
  lazymatch type of O with
  | _ /\ _ => first [ solve [ let G := fresh "G" in intro G; apply (proj1 O); sp_l0 ] | sp_sub1 constr:(proj2 O) ]
  end.
Local Ltac sp_subfp :=
  unfold sub_fp; cbn [outside];
  let x := fresh "x" in let O := fresh "O" in intros x O;
  repeat lazymatch goal with |- _ /\ _ => split end;
  first [ exact I | sp_sub1 O ].
Local Ltac sp_munch m m' MU :=
  repeat match goal with
  | H : munch ?Wq ?mq m |- _ =>
      apply (munch_trans Wq mq m m') in H;
      [ | lazymatch type of MU with munch ?W _ _ => apply (munch_weaken W Wq m m'); [ sp_subfp | exact MU ] end ]
  end.
Local Ltac transport_after_call segs m m' MU WM ::= (tryif sp_on then sp_munch m m' MU else idtac); transport_after_call_fast segs m m' MU WM.
Local Ltac shz_sc ::=
  tryif sp_on then
    first [ reflexivity
          | solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
          | solve [ geo_facts; sp_c1; Zify.zify; xlia Lia.zchecker ] ]
  else first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Lemma gzhdr_chain_st : forall s, gzhdr_chain s = gzhdr_st s.
Proof. intros s. destruct s. Local Ltac sp_on ::= fail. reflexivity. Local Ltac sp_on ::= idtac. Qed.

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
Proof. intros s. destruct s. Local Ltac sp_on ::= fail. reflexivity. Local Ltac sp_on ::= idtac. Qed.

(** ** The machine arms *)

Definition ZA_GZH_XFL : Z := (symaddr (Symbols.Asan.s_deflate + 0xd20)%Z).
Definition ZA_GZH_RET : Z := (symaddr (Symbols.Asan.s_deflate + 0x1090)%Z).

(**                    (1.4): the kit's spF with its 96 junk bytes split 32 / 8 / 56 and slot 32 = As+76.  CHAIN spills
    s5 there (`sd s5,32(sp)` at        ) and the return path reloads it (`ld s5,32(sp)` at        ) before B90, so the
    gzip arm's interfaces between the two (DKGZ2, DKFPGZ, DKFRGZ) carry it.  Same size as spF (232). *)
Definition spF32 (L : dlay) (flush : Z) (j0 j40 j128 j136 j152 : list byte) : list cell :=
  [CB 32 j0; C8 (wz (dl_As L + 76)); CB 56 j40; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz (gsh (dl_As L + 76)));
   C8 (wz (dl_As L)); CB 8 j128; CB 8 j136; C8 (wz (dl_S L + 24)); CB 8 j152; C8 (wz flush); C8 (wz (gsh (dl_S L + 24)));
   C8 (wz (gsh (dl_As L + 8))); C8 (wz (dl_As L + 8)); C8 (wz (gsh (dl_As L + 40))); C8 (wz (dl_As L + 40)); C8 (wz (dl_S L + 32));
   C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L))].

(** a spF32 frame is a spF frame (the three cells merged back into the 96 junk bytes) *)
Lemma rw_cells_spF32_spF : forall (m : mem) A L flush j0 j40 j128 j136 j152 cs,
  rw_cells asegs m A (spF32 L flush j0 j40 j128 j136 j152 ++ cs) ->
  rw_cells asegs m A (spF L flush (cells_bytes [CB 32 j0; C8 (wz (dl_As L + 76)); CB 56 j40]) j128 j136 j152 ++ cs).
Proof.
  intros m A L flush j0 j40 j128 j136 j152 cs H. unfold spF32 in H. unfold spF.
  apply (rw_cells_merge asegs m A [] [CB 32 j0; C8 (wz (dl_As L + 76)); CB 56 j40]) in H. exact H.
Qed.

Section GZHDRG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(*                    (1.4): the four gzip-arm interfaces, re-homed as the kit's (unit-d       ): SHB s2, As+76 s5,
   S+32 s10, As s11, pending's address / shadow s9 / s6; As+8 and its shadow are in the spill (184 / 176).  At CHAIN
   the arm reads s6 / s9 on the gzhead = NULL path (put_byte), so DKGZG keeps them where the kit's DKC drops them. *)
(** the status chain's first test (GZIP_STATE), a0 = status, with s9 / s6 = pending's address and shadow *)
Definition DKGZG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y12 y14 y15 y16 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m' ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (ds_status X)) (wz flush) y12
                         (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_CHAIN) fc None m' (seg_rom asegs)).

(** the gzip arm's call of flush_pending (return address ZA_GZH_RET        ), a0 = strm.  1.4: s10 still holds
    &strm->adler from part 1 (the return path reloads S+32 from slot 208 at        ), so s10 is free here *)
Definition DKFPGZ (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y23 y24 y26 y28 y29 y30 y31 : word)
         (j0 j40 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF32 L flush j0 j40 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz ZA_GZH_RET) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_S L))
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) y26 (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)).

(** flush_pending's return into the gzip arm (ZA_GZH_RET        ); s10 free as in DKFPGZ *)
Definition DKFRGZ (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y23 y24 y26 y28 y29 y30 y31 : word)
         (j0 j40 j128 j136 j152 : list byte) (m : mem),
    DI Σ c X (spF32 L flush j0 j40 j128 j136 j152) m ->
    evt asegs Q (MS (mkR (wz ZA_GZH_RET) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14
                         y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) y26 (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_GZH_RET) fc None m (seg_rom asegs)).

(** the XFL code (ZA_GZH_XFL        ): a0 = &s->pending_buf, a4 its shadow, a3 = strm, s9 / s6 = pending's address
    and shadow; s10 holds &strm->adler here (the arm's `add s10,s1,96`), so S+32 is not stated *)
Definition DKGZ2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y11 y12 y15 y16 y17 y19 y20 y23 y24 y26 y28 y29 y30 y31 : word)
         (j0 j40 j128 j136 j152 : list byte) (m' : mem),
    DI Σ c X (spF32 L flush j0 j40 j128 j136 j152) m' ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L + 16)) y11 y12
                         (wz (dl_S L)) (wz (gsh (dl_As L + 16))) y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) y26 (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_GZH_XFL) fc None m' (seg_rom asegs)).

(** a spF32 invariant is a spF invariant: where the gzip arm hands back to the kit's DKG (B90) *)
Lemma DI_spF32_spF : forall Σ c X j0 j40 j128 j136 j152 (m : mem),
  DI Σ c X (spF32 L flush j0 j40 j128 j136 j152) m ->
  DI Σ c X (spF L flush (cells_bytes [CB 32 j0; C8 (wz (dl_As L + 76)); CB 56 j40]) j128 j136 j152) m.
Proof.
  intros Σ c X j0 j40 j128 j136 j152 m H. unfold DI, DINVA in *. destruct H as (D1 & D2 & D3 & D4 & D5).
  exact (conj D1 (conj D2 (conj D3 (conj (rw_cells_spF32_spF m _ L flush j0 j40 j128 j136 j152 _ D4) D5)))).
Qed.

(** the two junk pieces of a spF32 frame have their lengths *)
Lemma DI_spF32_lens : forall Σ c X j0 j40 j128 j136 j152 (m : mem),
  DI Σ c X (spF32 L flush j0 j40 j128 j136 j152) m -> length j0 = 32%nat /\ length j40 = 56%nat.
Proof.
  intros Σ c X j0 j40 j128 j136 j152 m H. unfold DI, DINVA in H. destruct H as (_ & _ & _ & [[W _] _] & _).
  unfold spF32 in W. cbn [app cells_wf cell_wf] in W. destruct W as (W0 & _ & W40 & _). split; assumption.
Qed.

(** and back: a spF frame whose 96 junk bytes are the three cells' bytes is a spF32 frame *)
Lemma DI_spF_spF32 : forall Σ c X j0 j40 j128 j136 j152 (m : mem),
  length j0 = 32%nat -> length j40 = 56%nat ->
  DI Σ c X (spF L flush (cells_bytes [CB 32 j0; C8 (wz (dl_As L + 76)); CB 56 j40]) j128 j136 j152) m ->
  DI Σ c X (spF32 L flush j0 j40 j128 j136 j152) m.
Proof.
  intros Σ c X j0 j40 j128 j136 j152 m L0 L40 H. unfold DI, DINVA in *. destruct H as (D1 & D2 & D3 & D4 & D5).
  refine (conj D1 (conj D2 (conj D3 (conj _ D5)))).
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_dinit_kit.rw_cells_recastG asegs _ _ _ _ D4).
  - destruct D4 as [[W _] _]. unfold spF in W. unfold spF32. cbn [app cells_wf cell_wf] in W |- *.
    destruct W as (_ & W). split; [exact L0|]. split; [exact I|]. split; [exact L40|]. exact W.
  - unfold spF, spF32. cbn -[le8 le4 le2]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma defl_gzhdr1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_pending X -> ds_pending X + 8 <= 4 * lbG ->
  DKGZ2 Σ c Q (gzh8_st X) ->
  DKGZG Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X EST GZH RP0 RP8 K2. unfold DKGZG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haR L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haR] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb, SEPzS.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR as [ZS ST]. destruct ZS as (q1 & q2 & q3 & q4 & ZS). unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haR] in ZS.
  unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in ZS.
  pose proof ST as ST'. open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  (* 1.4: CHAIN spills As+76 to 32(sp), inside the spill's 96 junk bytes: split them 32 / 8 / 56 for the store *)
  apply (rw_cells_split_CB asegs _ _ [] 96 j0 _ [32; 8; 56]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  rewrite EST.
  zhide.
  (* status = 57: crc32(0L, Z_NULL, 0).  1.4: li 57; add s3,s11,56; sd s3,152(sp); sd s5,32(sp); bne *)
  zstep. zstep. zs. zs. zstep. closed_br.
  zstep. zstep. zstep. zstep. zstep.
  call (crc32_null_specA RT AF Σ lo).
  1: assumption.
  1: (apply AM; assumption).
  1: (first [assumption| lia]).
  1: (rewrite EU352; assumption).
  1: (rewrite EU352; unfold ZA_CRC32_STACK; lia).
  1: (rewrite EU352; unfold USTACK_TOP in *; lia).
  1: reflexivity.
  name_mem m1.
  (* strm->adler = 0 *)
  zstep. ck3. slT. zs.
  (* put_byte 31 *)
  zstep. ck3. slT. zstep. zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 31) ltac:(vm_compute; reflexivity).
  (* put_byte 139, put_byte 8 *)
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 139) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 8) ltac:(vm_compute; reflexivity).
  (* gzhead == Z_NULL *)
  rewrite GZH in GA.
  ck3. slT. zstep. zstep. closed_br.
  zstep. slT. zstep. slT.
  (* four zero MTIME bytes and a zero FLG byte *)
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  name_mem mC.
  (* the state is gzh8_st X, at the XFL code; the frame is spF32 (slot 32 = As+76, slot 152 = As+56) *)
  unfold DKGZ2 in K2; eapply (K2 F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j128 j136 (le8 (wz (dl_As L + 56)))).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| | assumption| | | |].
  all: try (rewrite EU352 in POST; exact POST).
  all: lazymatch goal with
       | |- DREPAGs _ _ _ _ _ _ _ _ =>
           split;
           [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, gzh8_st, crc32_init;
             cbn [app msg_ptr di_zcalloc di_zcfree haR]; unfold RZA_ZALLOC_AR, RZA_ZFREE_AR, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry; dsred; close_cells ZS
           | tr_groupsAGs MUf; unfold gzh8_st;
             constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite GZH; close_cells GA
                          | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                          | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| unfold gzh8_pb; close_lens_set LENS
                          | exact LAY0| assumption| assumption] ]
       | |- dout _ _ _ _ _ =>
           unfold gzh8_st; dsred;
           replace (dout asegs mC L rest0 (cset_adler (ds_strm X) crc32_init)) with (dout asegs mC L rest0 (ds_strm X)) by reflexivity;
           apply (dout_agree asegs m mC L rest0 _ DOUT RM0); apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]
       | |- Box _ => unfold gzh8_st; dsred; exact ROOM
       | |- rw_cells _ _ _ _ =>
           unfold spF32, deflA_saved; cbn [app];
           apply (rw_cells_C8_to_CB8 mC _ [CB 32 _; C8 (wz (dl_As L + 76)); CB 56 _; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8));
                                           C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L)); CB 8 j128; CB 8 j136; C8 (wz (dl_S L + 24))]);
           cbn [app]; exact FR
       end.
Qed.
End GZHDRG.
Arguments DKGZG : clear implicits.
Arguments DKFPGZ : clear implicits.
Arguments DKFRGZ : clear implicits.
Arguments DKGZ2 : clear implicits.
