(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_asan_malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 168 of its 186 lines of code are new or changed and 612 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_GzHdr.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_trkit Z_bkit Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require CrcB_kit CrcB_null.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.
Local Ltac gXT := rewrite xor_guard by lia; gT.

(** one put_byte's checks after its value is in a register: &pending_buf's and &pending's shadows (a5 / 136(sp)),
    pending++ (ld; ld; add; add; sd), UBSan's pointer guards, the byte's shadow *)
Local Ltac pb_checks :=
  zstep; slT; zstep; zstep; slT;
  zs; zs; zstep; zstep; zs; zstep; brT; zstep; zstep; zstep; gXT; zstep; brT; ck3; slT.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require DAB_GzModel.
Notation gz_xfl := DAB_GzModel.gz_xfl.
Notation gzhdr_chain := DAB_GzModel.gzhdr_chain.
Notation gzhdr_pb := DAB_GzModel.gzhdr_pb.
Notation gzhdr_st := DAB_GzModel.gzhdr_st.
Notation gzhdr_chain_st := DAB_GzModel.gzhdr_chain_st.
Notation gzip_header_eq := DAB_GzModel.gzip_header_eq.

(** The machine arm is walked in two halves, split before XFL (0x8908c): [gzh8_st] is the state after adler = 0
    and the first eight bytes; [gzhdr2_st] adds XFL, OS_CODE and BUSY_STATE to any state. *)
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

(* many range side goals of the steps hold without the disjunctive separation facts of the blocks *)
Local Ltac lia_nd := (repeat match goal with H : _ \/ _ |- _ => clear H end); lia.
(* a separation goal between two blocks of the layout needs at most the separation facts that name those blocks *)
Local Ltac lia_rel :=
  (repeat match goal with
   | L0 : dlay, H : _ \/ _ |- ?G =>
       match type of H with
       | context [?f L0] => lazymatch G with context [f L0] => fail | _ => clear H end
       end
   end); lia.
Local Ltac lia_sep := first [ lia_rel | sf_unhide; lia_rel ].
Local Ltac sp_lin :=
  lazymatch goal with
  | |- context [Z.shiftl _ _] => fail
  | |- context [bv_swrap _ _] => fail
  | _ => idtac
  end.
Local Ltac flia ::= first [ assumption | sp_lin; first [ lia_nd | lia | slim; lia ] ].
Local Ltac tslia ::= first [ exact I | solve [ repeat match goal with |- _ /\ _ => split end; first [ exact I | lia_sep ] ]
                           | lia_sep | split; [ lia_sep | exact I ] ].
Local Ltac store_ctx_pose full a bs k kfail ::=
  let Ha := fresh "dHa" in let Hl := fresh "dHl" in
  let nT := constr:(Z.of_nat (@length byte bs)) in

  tryif (first [ assert (Ha : (0 <= a)%Z) by first [ lia_rel | lia ]
               | lazymatch a with
                 | (?A0 + ?k)%Z =>
                     lazymatch goal with
                     | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                         pose proof (store_lb_of_bound A0 sz k nT HB (@eq_refl bool true)) as Ha
                     end
                 end ])
  then (
   tryif (first [ assert (Hl : (a + nT <= 2^64)%Z) by (simpl_sizes; slia)
                | lazymatch a with
                  | (?A0 + ?k)%Z =>
                      lazymatch goal with
                      | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                          pose proof (store_ub_of_bound A0 sz k nT HB (@eq_refl bool true)) as Hl
                      end
                  end ])
   then (store_ctx_of_facts full a bs Ha Hl ltac:(simpl_sizes; slia) k; clear Ha Hl)
   else (clear Ha; kfail))
  else kfail.
Local Ltac gXT ::= rewrite xor_guard by first [ lia_rel | lia ]; gT.
Lemma gzhdr2_gzh8 : forall s, gzhdr2_st (gzh8_st s) = gzhdr_st s.
Proof. intros s. unfold gzhdr2_st, gzh8_st, DAB_GzModel.gzhdr_st, gzh8_pb, DAB_GzModel.gzhdr_pb. reflexivity. Qed.

(** ** The machine arms *)

(** both image: the XFL code (after the eighth byte) and flush_pending's return into the arm *)
Definition ZA_GZH_XFL : Z := 0x9efcc.
Definition ZA_GZH_RET : Z := 0x9f4c8.

Section GZHDRG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** the status chain's first test (GZIP_STATE), a0 = status: compress_fuzzer's chain entry *)
Definition DKGZG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  DKC RT Σ0 L flush rest0 lo r me Σ c Q X.

(** the gzip arm's call of flush_pending (return address 0x89588), compress_fuzzer's [DKFPG] registers *)
Definition DKFPGZ (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz ZA_GZH_RET) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_S L))
                         y11 y12 y13 y14 y15 y16 y17 y18 (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8)))
                         y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bsegs)).

(** flush_pending's return into the gzip arm (0x89588), compress_fuzzer's [DKFRG] registers *)
Definition DKFRGZ (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz ZA_GZH_RET) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10
                         y11 y12 y13 y14 y15 y16 y17 y18 (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8)))
                         y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_GZH_RET) fc None m (seg_rom bsegs)).

(** the XFL code (0x8908c): a0 = &s->pending_buf, a5 its shadow, s0 = &s->pending, s3 = s *)
Definition DKGZ2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0)
         (y1 y5 y6 y7 y9 y11 y12 y13 y14 y16 y17 y18 y20 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' ->
    evt bsegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L + 16))
                         y11 y12 y13 y14 (wz (Z.shiftr (dl_As L + 16) 3 + SHB)) y16 y17 y18 (wz (dl_As L)) y20 (wz SHB) y22 y23 y24
                         y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_GZH_XFL) fc None m' (seg_rom bsegs)).

Lemma defl_gzhdr1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_pending X -> ds_pending X + 8 <= 65536 ->
  DKGZ2 Σ c Q (gzh8_st X) ->
  DKGZG Σ c Q X.
Proof.
  intros Σ c Q X EST GZH RP0 RP8 K2. unfold DKGZG, DKC, DKG. intros x20 x22 F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. pose proof (la_zS _ _ LAY) as SEPzS.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb, SEPzS.
  pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR as [ZS ST]. destruct ZS as (q1 & q2 & q3 & q4 & ZS). unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST'. open_DST ST. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  rewrite EST.
  zhide.
  (* status = 57: s + 56 to 128(sp), then crc32(0L, Z_NULL, 0) *)
  zstep. zstep. zstep. zstep. closed_br.
  zstep. zstep. zstep. zstep. zstep.
  call (CrcB_null.crc32_null_specA RT AF Σ lo).
  1: assumption.
  1: (apply AM; assumption).
  1: (first [assumption| lia]).
  1: (rewrite EU256; assumption).
  1: (rewrite EU256; unfold CrcB_kit.ZA_CRC32_STACK; lia).
  1: (rewrite EU256; unfold USTACK_TOP in *; lia).
  1: reflexivity.
  name_mem m1.
  (* strm->adler = 0 *)
  zstep. ck3. slT. zs.
  (* put_byte 31: &pending_buf (a0 = s + 16) and its shadow (a5) first *)
  zstep. ck3. slT. zstep. zstep. slT.
  zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 31) ltac:(vm_compute; reflexivity).
  (* put_byte 139, put_byte 8 *)
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 139) ltac:(vm_compute; reflexivity).
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 8) ltac:(vm_compute; reflexivity).
  (* gzhead (read through 128(sp) = s + 56) == Z_NULL *)
  rewrite GZH in GA.
  zstep. ck3. slT. zs. zstep. closed_br.
  (* four zero MTIME bytes and a zero FLG byte (sb zero) *)
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. slT. zstep. zstep. slT. zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  name_mem mC.
  (* the state is gzh8_st X, at the XFL code; 128(sp) holds s + 56 as its le8 bytes *)
  unfold DKGZ2 in K2; eapply (K2 F fc).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM);
    [assumption| first [exact STK| rewrite EU256 in POST; exact POST]| assumption| | | |].
  all: lazymatch goal with
       | |- DREP _ _ _ _ _ =>
           split;
           [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, gzh8_st, crc32_init;
             cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; dsred; close_cells ZS
           | clear - GZH MUf GA hA1 hA2 hA3 hA4 hA5 GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 LAY IO IOi IOo Bs Bw Bp Bh BS Blh Bimg Bb LO SPH LOS Rs Rw Rp Rh Rb RS SEPSs SEPzs SEPzb SEPsb SEPSb SEPzS SEPos SEPob; tr_groupsA MUf; unfold gzh8_st;
             constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite GZH; close_cells GA
                          | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                          | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| unfold gzh8_pb; close_lens_set LENS
                          | exact LAY0] ]
       | |- dout _ _ _ _ _ =>
           unfold gzh8_st; dsred;
           replace (dout bsegs mC L rest0 (cset_adler (ds_strm X) crc32_init)) with (dout bsegs mC L rest0 (ds_strm X)) by reflexivity;
           apply (dout_agree bsegs m mC L rest0 _ DOUT RM0); apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| clear - LAY IO IOi IOo Bs Bw Bp Bh BS Blh Bimg Bb LO SPH LOS Rs Rw Rp Rh Rb RS SEPSs SEPzs SEPzb SEPsb SEPSb SEPzS SEPos SEPob; cbn [disjoint_from]; slia]
       | |- Box _ => unfold gzh8_st; dsred; exact ROOM
       | |- rw_cells _ _ _ _ =>
           unfold spF, deflA_saved; cbn [app];
           apply (rw_cells_C8_to_CB8 mC _ [CB 56 j0; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_As L + 76)));
                                          C8 (wz (dl_As L + 76)); C8 (wz (dl_As L + 8)); C8 (wz (gsh (dl_As L + 8)));
                                          C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz flush)]);
           cbn [app]; exact FR
       end.
Qed.
End GZHDRG.
