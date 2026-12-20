(* W5BD clone (                         ,                       ): W5BR/G/Zg_defl_ifaceA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_defl_ifaceA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_defl_ifaceA.v from live:BOBB/Zg_defl_ifaceA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 829238d68481d0f2ee0a5604d257b6b7 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_path.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_defl_path.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_adler32_ifaceA.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation defl_pathg := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_defl_path.defl_pathg.

Definition ZA_DEFLATE_STORED : Z := 0x8e290.
Definition ZA_TR_STORED_BLOCK_G : Z := 0x97a28.

Definition ZA_TSB_STACK_G : Z := 80 + RT_STACK.
Definition ZA_STO_STACK : Z := 384 + RT_STACK.

Definition ZA_STO_COST : Z := 0.

(* deflate()'s credit (the team     's              , forced as corrected at       ).  W counts the work a deflate
   state still holds: the symbols in its buffer (sym_next / 3), its lookahead, its input left and its held literal.
   A call spends 3 credits per _tr_flush_block (ZA_TRFB_COST): one per full symbol buffer, which W pays for (LB - 1
   symbols leave it, LB = ds_lit_bufsize d; team            , form (1)), and the strategy's tail block when the call
   runs it (forced = 1).  So (LB - 1) * spend <= 3 * (W d - W d') + (LB - 1) * 3 * forced, which for an integer
   spend is spend <= za_wpost d d' forced;
   the call needs za_wpre d forced credits at its entry.  The strategies' posts (deflate_slow, deflate_fast) also
   bound the spend by that entry credit (Z.min): deflate_core's walk keeps its later calls within its own credit by it. *)
Definition za_W (d : deflate_state) : Z :=
  ds_sym_next d / 3 + ds_lookahead d + cs_avail_in (ds_strm d) + ds_match_available d.
Definition za_wpre (d : deflate_state) (fo : Z) : Z :=
  (3 * za_W d + 3 * (ds_lit_bufsize d - 1) * fo + (ds_lit_bufsize d - 2)) / (ds_lit_bufsize d - 1).
Definition za_wpost (d d' : deflate_state) (fo : Z) : Z :=
  (3 * (za_W d - za_W d') + 3 * (ds_lit_bufsize d - 1) * fo) / (ds_lit_bufsize d - 1).

(* forced = 1 exactly when the call runs its strategy's tail FLUSH_BLOCK, the one after the input loop (deflate_tail:
   FLUSH_BLOCK(s, 1) at Z_FINISH, else FLUSH_BLOCK(s, 0) when sym_next <> 0).  r is the input loop's result and pre the
   strategy's steps between the loop and deflate_tail (deflate_slow_eq / deflate_fast_eq give deflate_slow /
   deflate_fast in this form); a loop that returns a block state skips the tail.  deflate_stored has no tail block. *)
Definition tail_forced (t : deflate_state) (flush : Z) : Z :=
  if (flush =? Z_FINISH) || negb (ds_sym_next t =? 0) then 1 else 0.
Definition loop_forced (r : deflate_state * option block_state) (pre : deflate_state -> deflate_state) (flush : Z) : Z :=
  match snd r with Some _ => 0 | None => tail_forced (pre (fst r)) flush end.
Definition slow_pre (s1 : deflate_state) : deflate_state :=
  tail_st (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1).
Definition slow_forced (d : deflate_state) (flush : Z) : Z := loop_forced (deflate_slow_loop (lz_fuel d) d flush) slow_pre flush.
Definition fast_forced (d : deflate_state) (flush : Z) : Z := loop_forced (deflate_fast_loop (lz_fuel d) d flush) tail_st flush.
Definition huff_forced (d : deflate_state) (flush : Z) : Z :=
  loop_forced (deflate_huff_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush.
Definition rle_forced (d : deflate_state) (flush : Z) : Z :=
  loop_forced (deflate_rle_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush.
(* run_compress_func's dispatch *)
Definition strat_forced (s : deflate_state) (flush : Z) : Z :=
  if ds_level s =? 0 then 0
  else if ds_strategy s =? Z_HUFFMAN_ONLY then huff_forced s flush
  else if ds_strategy s =? Z_RLE then rle_forced s flush
  else if ds_level s <=? 3 then fast_forced s flush
  else slow_forced s flush.
(* deflate_core's text (P.Z_defl_path.deflate_core_eq) up to deflate_blocks' compress branch; every other exit is 0 *)
Definition fc_blocks (s : deflate_state) (flush : Z) : Z :=
  if P.Z_defl_path.blk_cond s flush then strat_forced s flush else 0.
Definition fc_gz (s : deflate_state) (flush : Z) : Z :=
  let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header s else (s, None) in
  match r with Some _ => 0 | None => fc_blocks s flush end.
Definition fc_hdr (s : deflate_state) (flush : Z) : Z :=
  let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
  match r with Some _ => 0 | None => fc_gz s flush end.
Definition fc_body (s : deflate_state) (flush : Z) : Z :=
  if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0) then 0
  else fc_hdr (if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s) flush.
Definition defl_forced_core (s : deflate_state) (flush : Z) : Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then 0
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH) then 0
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then 0
  else let '(s2, r) := P.Z_defl_path.dc_pend s flush in
       match r with Some _ => 0 | None => fc_body s2 flush end.

Definition ZA_SLOW_COSTG (d : deflate_state) (flush : Z) : Z := za_wpre d (slow_forced d flush).
Definition ZA_DEFL_COSTG (d : deflate_state) (flush : Z) : Z := za_wpre d (defl_forced_core d flush).

Section Stmts.
Variable RT : rt_sig.

Definition fill_window_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (inp : list Z) (nout lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DREPAGs haI bosegs m L d wsG hsG lbG -> din bosegs m L inp -> din_tie inp d ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_FW_STACK <= bv_unsigned sp -> ZA_FW_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haI L wsG hsG lbG (zlength inp) nout lo (bv_unsigned sp) -> (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) ->
  fw_wf wsG hsG d -> cs_avail_in (ds_strm d) < 2^31 ->
  - 2 ^ 62 <= ds_block_start d < 2 ^ 62 ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_FILL_WINDOW m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fw_W L wsG hsG lbG lo (bv_unsigned sp)) ZA_FW_COST m
            (fun _ m' => ReturnFrame.window (fun next => DREPAGs haI bosegs m' L next wsG hsG lbG) None (fill_window d))).

Definition deflate_slow_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haI bosegs m L d wsG hsG lbG -> din bosegs m L inp -> din_tie inp d -> dout bosegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_SLOW_STACK <= bv_unsigned sp -> ZA_SLOW_COSTG d flush <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  slow_safe d flush -> 0 <= flush <= 5 ->
  ds_w_size d = wsG -> ds_hash_size d = hsG -> ds_lit_bufsize d = lbG -> ds_sym_end d = (lbG - 1) * 3 ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow d flush)))) <= length rest0)%nat ->
  sbs_ok (lz_fuel d) d flush -> slow_fe d flush ->
  - 2 <= ds_wrap d <= 2 ->  (* [14]         B port of           's ASan          wrap's range, the 1.4 FLUSH_BLOCK(s, 1) reads s->wrap *)
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_SLOW m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            (Z.min (za_wpost d (fst (deflate_slow d flush)) (slow_forced d flush)) (ZA_SLOW_COSTG d flush)) m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_slow d flush) /\
               ReturnFrame.block (fun next => DREPAGs haI bosegs m' L next wsG hsG lbG)
                 (fun next => dout bosegs m' L rest0 (ds_strm next)) None (deflate_slow d flush))).

Definition deflate_stored_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haI bosegs m L d wsG hsG lbG -> din bosegs m L inp -> din_tie inp d -> dout bosegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_STO_STACK <= bv_unsigned sp -> ZA_STO_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  st_entry d -> 0 <= flush <= 5 ->
  ds_w_size d = wsG -> ds_lit_bufsize d = lbG -> ds_pending_buf_size d = 4 * lbG ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored d flush)))) <= length rest0)%nat ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_STORED m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp)) ZA_STO_COST m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_stored d flush) /\
               ReturnFrame.block (fun next => DREPAGs haI bosegs m' L next wsG hsG lbG)
                 (fun next => dout bosegs m' L rest0 (ds_strm next)) None (deflate_stored d flush))).

Definition tr_stored_block_cpsAg : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (buf : option Z) (len last lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (dl_As L) -> a1 = wz (match buf with Some off => dl_Aw L + off | None => 0 end) -> a2 = wz len -> a3 = wz last ->
  DSTAGs haI bosegs m L s wsG hsG lbG -> denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_TSB_STACK_G <= bv_unsigned sp ->
  BINV (4 * lbG) s -> ds_pending (tr_stored_block s buf len last) <= 4 * lbG -> (len <> 0 -> buf <> None) ->
  fb_buf_okG wsG buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_TR_STORED_BLOCK_G m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] 0 m
            (fun _ m' => DSTAGs haI bosegs m' L (tr_stored_block s buf len last) wsG hsG lbG)).

Definition deflate_in_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haI bosegs m L d wsG hsG lbG -> din bosegs m L inp -> dout bosegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp -> ZA_DEFL_COSTG d flush <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK) -> ds_sym_end d = (lbG - 1) * 3 -> 0 <= ds_lookahead d ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  defl_pathg inp flush (deflate_core d flush) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            (za_wpost d (fst (deflate_core d flush)) (defl_forced_core d flush)) m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREPAGs haI bosegs m' L (fst (deflate_core d flush)) wsG hsG lbG /\ dout bosegs m' L rest0 (ds_strm (fst (deflate_core d flush))))).

End Stmts.
