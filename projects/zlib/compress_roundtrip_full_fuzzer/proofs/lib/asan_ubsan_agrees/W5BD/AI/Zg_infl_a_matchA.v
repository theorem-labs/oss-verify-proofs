(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_matchA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_matchA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_matchA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_matchA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_matchA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb d739b3ac1cc56d6e4cecb58c652c5028 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_a_match.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Local Notation mc_obn := RefInflateA_MATCH1.mc_obn.
Local Notation mc_src := RefInflateA_MATCH1.mc_src.
Local Notation from_ok := Zg_infl_a_match.from_ok.
Local Notation mtw := Zg_infl_a_match.mtw.

Definition PC_MT_L : Z := 0xa5194.
Definition PC_MT_P : Z := 0xa51c0.
Definition PC_MT_X : Z := 0xa5210.
Definition PC_MATCH_Bg : Z := 0xa4f30.
Definition PC_MATCH_Tg : Z := 0xa516c.
Definition PC_MATCH_W : Z := 0xa5124.

Definition mt_baseA (X : ictx) (from : fromptr) : Z :=
  match from with FWin i => il_Aw (ix_L X) + i | FOut i => il_NO (ix_L X) + i end.

Definition iframeP (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 j0 j8 j16 j232 j320 j544 j552, (ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_ret r0 = ir_ret r /\ ir_next r0 = ir_next r /\ ir_left r0 = ir_left r)
    /\ rw_cells bsegs m (ix_spb X) (iframe_cells X r0 (wz (ir_ret r0)) j0 j8 j16 j232 j320 j544 j552).
Definition IMEMP := IMEMg iframeP.
Definition IMEMP_intro := IMEMg_intro iframeP.

Section P.
Variable RT : rt_sig.
Definition ILOOPp (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (h25 q) (h26 q) (wz (ix_Fr X)) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom bsegs)
    /\ IMEMP X w m /\ ART RT Σ m.
Lemma ILOOPp_intro : forall X w Σ pc x26 x2 x3 x4 x5 x6 x1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x22 x30 x21 x27 x20 x24 x25 x31 x28 x29 x7 F (fc : fcsr0) m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEMP X w m -> ART RT Σ m ->
  ILOOPp X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILOOPp. eexists. split; [reflexivity| split; assumption]. Qed.
End P.

Ltac ma_close_imemp RT AF m c :=
  lazymatch goal with |- IMEMP ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMP_intro
    ltac:(idtac; lazymatch goal with |- iframeP _ ?r' _ => lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NO _ + ir_put ?rr] =>
          exists (irset_put r' (ir_put rr)); do 7 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  end end.

Lemma PATG_mt : forall X s c r s' from n,
  PATG X (mkW s c r) -> is_mode s = MATCH -> ir_out r = arr_len (ic_outbuf c) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s -> is_check s' = is_check s ->                         
  is_window_blk s' = is_window_blk s -> is_window s' = is_window s -> is_last s' = is_last s -> is_havedict s' = is_havedict s ->
  is_back s' = is_back s -> (is_mode s' = MATCH \/ is_mode s' = LEN) ->
  0 <= ir_put r -> 0 < n <= ir_left r -> ir_put r + ir_left r = arr_len (ic_outbuf c) ->
  from_ok (is_window s) (ic_outbuf c) (ir_put r) n from ->
  PATG X (mkW s' (mt_c s c r from n) (irset_put (irset_left r (ir_left r - n)) (ir_put r + n))).
Proof.
  intros X s c r s' from n HP HM HOUT Ew Ewb Ehd Efl Eck Ewk Ewn Ela Ehv Ebk Hmd Hp Hn Hpl FOK.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & PBK). cbn [w_s w_c w_r] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  unfold PATG, OBYT, ISR, mt_c. ired. rewrite Ew, Ewb, Ehd, Efl, Eck, Ewk, Ewn, Ela, Ehv, RefInflateA_MATCH1.mc_obn_len.
  split; [exact Pw|]. split; [exact Pwb|]. split; [exact Phd|]. split; [left; exact Pf0|].
  split; [unfold LEN, MATCH, FLAGS, HCRC in *; lia|].
  split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
  split; [split; assumption|].
  split.
  { split; [intros i Hi; apply (Zg_infl_a_match.mc_obn_typed (is_window s) (ic_outbuf c) (ir_put r) n from); try assumption; rewrite ?Z2Nat.id by lia; lia|].
    split; [exact POW|]. split; [lia|].
    split; [| exact PHW].
    unfold NOPUTb. destruct Hmd as [E|E]; rewrite E; reflexivity. }
  unfold bk_ok in *. rewrite Ebk. rewrite HM in PBK. unfold bkmax in *.
  destruct Hmd as [E|E]; rewrite E; cbn; cbn in PBK; lia.
Qed.

Section A_MATCHG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition MTL (X : ictx) (r : iregs) (from : fromptr) (n : Z) (j : nat) (q : iscrh) : Prop :=
  h12 q = wz (mt_baseA X from + Z.of_nat j) /\ h14 q = wz (mt_baseA X from + Z.of_nat j)
  /\ h11 q = wz (il_NO (ix_L X) + (ir_put r + Z.of_nat j)) /\ h16 q = wz (il_NO (ix_L X) + (ir_put r + Z.of_nat j))
  /\ h13 q = wz (n - Z.of_nat j) /\ h15 q = wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)
  /\ h28 q = wz (ir_bits r) /\ h7 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

Definition MTX (X : ictx) (r : iregs) (n : Z) (q : iscrh) : Prop :=
  h10 q = wz (il_NO (ix_L X) + (ir_put r + n)) /\ h15 q = wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)
  /\ h28 q = wz (ir_bits r) /\ h7 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

Lemma mtG_loop : forall k X s1 c r from n j Σ q ms,
  ILOOPp RT X (mtw s1 c r from j) Σ PC_MT_L q ms -> MTL X r from n j q ->
  ix_ok X -> IΣ RT X Σ -> (is_window_blk s1 <> None -> ix_hasw X = true) ->
  0 <= ir_put r -> ir_put r + n <= arr_len (ic_outbuf c) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) -> n < 2^31 ->
  0 <= arr_len (ix_input X) -> 0 <= ir_next r ->
  from_ok (is_window s1) (ic_outbuf c) (ir_put r) n from ->
  match from with FWin _ => is_window_blk s1 <> None /\ arr_len (is_window s1) = (iwsz s1) | FOut _ => True end ->
  (forall t, 0 <= t < ir_put r -> 0 <= arr_get (ic_outbuf c) t < 256) ->
  Z.of_nat j + Z.of_nat k = n -> (0 < k)%nat ->
  is_wbits s1 = ix_wb X ->   (* [N4a] *)
  evt bsegs (fun ms' => exists q', ILOOPp RT X (mtw s1 c r from (Z.to_nat n)) Σ PC_MT_X q' ms' /\ MTX X r n q') ms.
Proof.
  induction k as [|k IH]; intros X s1 c r from n j Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS Pwin Rp Rpn Pout Rn31 LIN0 RNX FOK FW TOB Hjk Hk HWBX; [lia|].
  destruct HL as (m & -> & HMEM & HA). unfold MTL in HQ. hred_in HQ.
  destruct HQ as (E12 & E14 & E11 & E16 & E13 & E15 & E28 & E7 & E23 & E1).
  subst x12 x14 x11 x16 x13 x15 x28 x7 x23 x1. hred.
  unfold Zg_infl_a_match.mtw in HMEM.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fret & Fnext & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fret, Fnext, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. ired_in OUT. ired_in FRM. ired_in ZS. ired_in CPA.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  set (put0 := ir_put r) in *. set (ob := ic_outbuf c) in *. set (win := is_window s1) in *.
  set (obj := mc_obn win ob put0 from j) in *.
  pose proof (RefInflateA_MATCH1.mc_obn_len win ob put0 from j) as LOBJ. fold obj in LOBJ.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c obj) (put0 + Z.of_nat j) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (Zg_infl_a_match.mc_src_typed win ob put0 n from (Z.of_nat j) FOK TOB ltac:(lia)) as RV.
  set (v := mc_src win ob put0 from (Z.of_nat j)) in *.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS. ired_in ZS.

  assert (SRC : exists pp kk, acc bsegs m pp kk /\ 0 < pp /\ pp + kk <= rt_sp0 RT Σ - STACK_WIN /\ pp <= mt_baseA X from + Z.of_nat j /\ mt_baseA X from + Z.of_nat j + 1 <= pp + kk).
  { destruct from as [i|i]; cbn [mt_baseA Zg_infl_a_match.from_ok] in FOK |- *.
    - destruct FW as [NWB LW]. unfold iwsz in LW. rewrite HWBX in LW. exists (il_Aw (ix_L X)), (2 ^ ix_wb X).   (* [N4a] *)
      pose proof (ix_win_live RT X Σ XO HS (Pwin NWB)) as INw. pose proof (af_live_range RT AF Σ m _ _ HA INw) as (W1 & W2 & _).
      split; [exact (proj2 (af_acc_live RT AF Σ m _ _ HA INw))| lia].
    - (* n = 0: the room's home is a live chunk or a caller's frame slot *)
      destruct (ix_out_home RT AF X Σ m XO HS HA CPA) as (q & l & Hq1 & Hq2 & _ & ACq & R1 & R2 & _). exists q, l. split; [exact ACq| lia]. }
  destruct SRC as (pp & kk & ACC & Hr1 & Hr2 & Hp1 & Hp2).
  destruct (ACC (mt_baseA X from + Z.of_nat j - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (mt_baseA X from + Z.of_nat j - pp)) with (mt_baseA X from + Z.of_nat j) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  assert (RSRC : 0 < mt_baseA X from + Z.of_nat j /\ mt_baseA X from + Z.of_nat j + 1 < 2^47).
  { rewrite SP0 in *. lia. }
  pose proof (u8ro_read bsegs m ((mt_baseA X from + Z.of_nat j) / 8 + SHB) [b] 0 b (wz (Z.shiftr (mt_baseA X from + Z.of_nat j) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 Hr1 Hr2.

  assert (RDS : ov_read_bytes bsegs m (wa (mt_baseA X from + Z.of_nat j)) 1 = Some [Z_to_bv 8 v]).
  { destruct from as [i|i]; cbn [mt_baseA Zg_infl_a_match.from_ok] in FOK |- *.
    - destruct FW as [NWB LW]. pose proof GW as GWc. unfold iwin in GWc.
      destruct (is_window_blk s1) as [wb|]; [| exfalso; exact (NWB eq_refl)]. cbn [Z_irep.win_addr] in GWc.
      pose proof (RefInflateA_MATCH1.mc_read win ob put0 (FWin i) j ltac:(lia) ltac:(lia) I) as MR. rewrite RefInflateA_MATCH1.from_add_Win in MR. fold v in MR.
      rewrite <- MR. replace (il_Aw (ix_L X) + i + Z.of_nat j) with (il_Aw (ix_L X) + (i + Z.of_nat j)) by lia.
      exact (u8arr_read bsegs _ _ _ (i + Z.of_nat j) _ _ GWc (av8_nth win (iwsz s1) (i + Z.of_nat j) ltac:(lia)) ltac:(lia) eq_refl).
    - pose proof (RefInflateA_MATCH1.mc_read win ob put0 (FOut i) j ltac:(lia) ltac:(lia) ltac:(cbn; lia)) as MR. rewrite RefInflateA_MATCH1.from_add_Out in MR. fold obj in MR. fold v in MR.
      rewrite <- MR. replace (il_NO (ix_L X) + i + Z.of_nat j) with (il_NO (ix_L X) + (i + Z.of_nat j)) by lia.
      exact (u8arr_read bsegs _ _ _ (i + Z.of_nat j) _ _ OUT (Z_infl_defs2.iout_bytes_nth (ix_rest0 X) (icset_outbuf c obj) (put0 + Z.of_nat j) (i + Z.of_nat j) ltac:(lia)) ltac:(lia) eq_refl). }

  destruct (ix_out_home RT AF X Σ m XO HS HA CPA) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq).   (* n = 0: chunk or frame slot *)
  destruct (ACC (il_NO (ix_L X) + (put0 + Z.of_nat j) - q) ltac:(lia)) as (b2 & BY2 & SHOK2). clear ACC.
  replace (q + (il_NO (ix_L X) + (put0 + Z.of_nat j) - q)) with (il_NO (ix_L X) + (put0 + Z.of_nat j)) in BY2, SHOK2 by lia.
  assert (BB2 : bv_unsigned b2 < 8) by (destruct SHOK2 as [H|H]; lia).
  unfold shad in BY2.
  pose proof (u8ro_read bsegs m ((il_NO (ix_L X) + (put0 + Z.of_nat j)) / 8 + SHB) [b2] 0 b2 (wz (Z.shiftr (il_NO (ix_L X) + (put0 + Z.of_nat j)) 3 + SHB)) BY2 eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD2.
  clear Hq1 Hq2 INq BY2.
  pose proof (xo_no _ XO) as XNO.
  zhide. unfold PC_MT_L.

  zs. zs. zs. br_true. zs. zs. br_true.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y6 y10 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 y6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_MT_P) fc rv mm ro)) end).
  { intros y6 y10. unfold PC_MT_P.

    zs. zs. zs. rewrite (sxb_small b2) by lia. clear RD2.
    zs. cbv beta. rewrite (bv8_small v) by exact RV. clear RDS.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST2 : forall y6 y10 : word,
          evt sg Q (MS (mkR x1 x2 x3 x4 x5 y6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_MATCH_C) fc rv mm ro)) end).
    { intros z6 z10. unfold PC_MATCH_C.

      zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. pose proof (proj2 (ix_zsh_apart RT AF X Σ m XO HS HA)) as ZSHNO.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS.
      pose proof (u8arr_store_ok bsegs _ _ _ (put0 + Z.of_nat j) (wa (il_NO (ix_L X) + (put0 + Z.of_nat j))) OUT ltac:(lia) eq_refl) as SOK.
      zs. rewrite le1_wz_byte by exact RV.
      pose proof (u8arr_write bsegs _ _ _ (put0 + Z.of_nat j) (Z_to_bv 8 v) OUT ltac:(lia)) as OUT2. clear OUT.
      store_done.
      clear SEPNO ZSHNO.
      rewrite Z_infl_defs.iout_bytes_store in OUT2 by (cbn [ic_outbuf icset_outbuf]; lia). cbn [ic_outbuf icset_outbuf] in OUT2.
      replace (put0 + Z.of_nat j + 1) with (put0 + Z.of_nat (S j)) in OUT2 by lia.
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set obj (put0 + Z.of_nat j) v)) (put0 + Z.of_nat (S j)) ltac:(cbn [ic_outbuf icset_outbuf]; lia)) as LOB2.
      apply (f_equal Z.of_nat) in LOB2.
      zs. zs. zs. rewrite ?swrap32_small by lia. zs. br_cases K.
      -
        eapply (IH X s1 c r from n (S j) Σ);
          [ unfold Zg_infl_a_match.mtw; cbn [RefInflateA_MATCH1.mc_obn]; fold win ob put0; fold obj; fold v;
            eapply ILOOPp_intro; try reflexivity; [| exact (AM _ MU WM)]
          | unfold MTL; hred; rewrite Nat2Z.inj_succ; repeat split; ireg
          | exact XO | exact HS | exact Pwin | exact Rp | exact Rpn | exact Pout | exact Rn31 | exact LIN0 | exact RNX | exact FOK | exact FW | exact TOB | lia | lia | exact HWBX ].   (* [N4a] *)
        ired. ma_close_imemp RT AF m c.
      -
        assert (EJ : Z.to_nat n = S j) by lia.
        zs. apply evt_done. eexists. rewrite EJ. split.
        + unfold Zg_infl_a_match.mtw; cbn [RefInflateA_MATCH1.mc_obn]; fold win ob put0; fold obj; fold v.
          eapply ILOOPp_intro; try reflexivity; [| exact (AM _ MU WM)].
          ired. ma_close_imemp RT AF m c.
        + unfold MTX; hred. repeat split; ireg. }
    zs. destruct SHOK2 as [G0 | (G1 & G2)].
    + rewrite G0. if_false. apply REST2.
    + ifT. zs. zs.
      replace (Z.land (il_NO (ix_L X) + (put0 + Z.of_nat j)) 7) with ((il_NO (ix_L X) + (put0 + Z.of_nat j)) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      ifT_s. apply REST2. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (mt_baseA X from + Z.of_nat j) 7) with ((mt_baseA X from + Z.of_nat j) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Definition MTT (X : ictx) (r : iregs) (from : fromptr) (n : Z) (q : iscrh) : Prop :=
  h13 q = wz n /\ h14 q = wz (mt_baseA X from) /\ h15 q = wz (Z.shiftr (il_As (ix_L X) + 108) 3 + SHB)
  /\ h28 q = wz (ir_bits r) /\ h7 q = wz (ir_have r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

Lemma mtG_tail : forall X s c r from n Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_MATCH_Tg q ms -> MTT X r from n q ->
  ix_ok X -> IΣ RT X Σ -> (is_window_blk s <> None -> ix_hasw X = true) ->
  0 <= ir_put r -> 0 < n -> n <= ir_left r -> n <= is_length s -> is_length s < 2^32 ->
  ir_put r + ir_left r = arr_len (ic_outbuf c) -> arr_len (ic_outbuf c) = Z.of_nat (length (ix_rest0 X)) -> arr_len (ic_outbuf c) < 2^31 ->
  0 <= arr_len (ix_input X) -> 0 <= ir_next r ->
  from_ok (is_window s) (ic_outbuf c) (ir_put r) n from ->
  match from with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s) | FOut _ => True end ->
  (forall t, 0 <= t < ir_put r -> 0 <= arr_get (ic_outbuf c) t < 256) -> 0 <= is_mode s < 2^31 ->
  is_wbits s = ix_wb X ->   (* [N4a] *)
  evt bsegs (IPOST RT X Σ (Zg_infl_a_match.mt_res s c r from n)) ms.
Proof.
  intros X s c r from n Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
         HL HQ XO HS Pwin Rp Hn0 Hnl HnL RLEN Rpl Pout Pout1 LIN0 RNX FOK FW TOB RMODE HWBX.
  destruct HL as (m & -> & HMEM & HA). unfold MTT in HQ. hred_in HQ.
  destruct HQ as (E13 & E14 & E15 & E28 & E7 & E23 & E1).
  subst x13 x14 x15 x28 x7 x23 x1. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL.
  lazymatch type of GW with iwin _ _ _ ?sx => assert (PwinW : is_window_blk sx <> None -> ix_hasw X = true) by exact Pwin end.
  zhide. unfold PC_MATCH_Tg.

  zs. zs. rewrite ESL. zs.
  zs. rewrite ?(bv_swrap32_id (ir_left r - n)) by lia. rewrite ?bv_swrap32_sub_land. rewrite ?(bv_swrap32_id (ir_left r - n)) by lia. zs.
  zs. rewrite bv_swrap32_sub_land. set (l1 := bv_swrap 32 (is_length s - n)). pose proof (bv_swrap32_range (is_length s - n)) as Rl1. fold l1 in Rl1.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
  try (pose proof (xo_sw _ XO) as XSW; unfold apart in XSW).
  zs. clear XSEP.
  zs. zs. zs.
  set (s1 := iset_length s (is_length s - n)). set (r' := irset_left r (ir_left r - n)).

  eapply evt_cut.
  { eapply (mtG_loop (Z.to_nat n) X s1 c r' from n 0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ unfold Zg_infl_a_match.mtw; cbn [RefInflateA_MATCH1.mc_obn Z.of_nat]; eapply ILOOPp_intro; try reflexivity; [| exact (AM _ MU WM)]
      | unfold MTL; hred; subst r'; cbn [Z.of_nat ir_put ir_bits ir_hold ir_have ir_next irset_left]; rewrite !Z.add_0_r; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact Pwin | subst r'; cbn; exact Rp | subst r'; cbn; lia | exact Pout | lia | exact LIN0 | subst r'; cbn; exact RNX | exact FOK | exact FW | exact TOB | lia | lia | exact HWBX ].   (* [N4a] *)
    subst s1 r'. unfold iset_length. ired. rewrite ?Z.add_0_r. ma_close_imemp RT AF m c. }
  clear FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM AM HA LOB XOS p1 p2 dt p3 resv j0 j8 j16 j232 j320 j544 j552.
  intros ms1 ([y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 y23 y25 y26 y28 y29 y30 y31 F1 fc1] & HL1 & HX1).
  destruct HL1 as (mq & -> & HMEM & HA). unfold MTX in HX1. hred_in HX1.
  destruct HX1 as (E10 & E15 & E28 & E7 & E23 & E1).
  subst y10 y15 y28 y7 y23 y1. hred.
  unfold Zg_infl_a_match.mtw in HMEM. rewrite Z2Nat.id in HMEM by lia. subst r'. cbn [ir_put ir_bits ir_hold ir_have ir_next irset_left irset_put ir_in ir_out ir_ret ir_left] in HMEM |- *.
  change (icset_outbuf c (mc_obn (is_window s1) (ic_outbuf c) (ir_put r) from (Z.to_nat n))) with (mt_c s c r from n) in HMEM |- *.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fret & Fnext & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fret, Fnext, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ired_in FRM. ired_in OUT. ired_in ZS. ired_in ST.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (mt_c s c r from n) (ir_put r + n) ltac:(lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) mq) as MU. pose proof (wmono_refl bsegs mq) as WM.
  assert (AM : forall m', munch (ix_WfS X) mq m' -> wmono bsegs mq m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ mq m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. subst s1. ired_in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS. ired_in ZS.
  lazymatch type of GW with iwin _ _ _ ?sx => assert (PwinL : is_window_blk sx <> None -> ix_hasw X = true) by exact Pwin end.
  lazymatch type of GW with iwin _ _ _ ?sx => assert (PwbL : is_window_blk sx <> None -> is_wbits sx = ix_wb X) by (intros _; exact HWBX) end.   (* [N4a] *)
  unfold PC_MT_X. unfold Zg_infl_a_match.mt_res. cbv zeta.

  zs. zs. zs. if_false. zs. zs. rewrite (sx32_wz_u (is_length s - n)). fold l1. zs. zs. zs.
  zs. br_cases K.
  -
    apply (proj1 (land64_zero_iff l1 ltac:(lia))) in K. unfold l1 in K. apply (proj1 (bv_swrap32_zero_iff (is_length s - n) ltac:(lia))) in K.
    replace (is_length s - n =? 0) with true by (symmetry; apply Z.eqb_eq; exact K).
    zs. zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
    try (pose proof (xo_sw _ XO) as XSW; unfold apart in XSW).
    zs. clear XSEP. zs.
    apply evt_done. cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode, iset_length. ired. ma_close_imem RT AF mq c.
  - assert (K' : is_length s - n <> 0).
    { intros E. apply K. apply (proj2 (land64_zero_iff l1 ltac:(lia))). unfold l1. apply (proj2 (bv_swrap32_zero_iff (is_length s - n) ltac:(lia))). exact E. }
    replace (is_length s - n =? 0) with false by (symmetry; apply Z.eqb_neq; exact K').
    zs. apply evt_done. cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_length. ired. ma_close_imem RT AF mq c.
Qed.

Lemma mtG_after : forall X s c r from n Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_MATCH_Tg q ms -> MTT X r from n q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> is_mode s = MATCH -> ir_out r = arr_len (ic_outbuf c) ->
  0 <= ir_put r -> 0 < n <= ir_left r -> n <= is_length s -> is_length s < 2^32 -> ir_put r + ir_left r = arr_len (ic_outbuf c) -> 0 <= ir_next r ->
  from_ok (is_window s) (ic_outbuf c) (ir_put r) n from ->
  match from with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = (iwsz s) | FOut _ => True end ->
  evt bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r from n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r from n))) ms.
Proof.
  intros X s c r from n Σ q ms HL HQ XO HS HP HM HOUT Rp Hn HnL RLEN Rpl RNX FOK FW.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  eapply evt_mono.
  { exact (mtG_tail X s c r from n Σ q ms HL HQ XO HS Pwin Rp ltac:(lia) ltac:(lia) HnL RLEN Rpl Pout ltac:(rewrite Pout; exact Pout1) ltac:(lia) RNX FOK FW POB RMODE Pwb). }   (* [N4a] *)
  cbv beta. intros ms' H'. split; [exact H'|].
  unfold Zg_infl_a_match.mt_res. destruct (is_length s - n =? 0); cbn [wof];
    (* [N4a]         P4 resolve: BOTH. The both lineage moved these lemmas to W5B/B/Zg_infl_a_match2A; r9b's hunks go there *)
    (eapply PATG_mt; [exact HP| exact HM| exact HOUT| reflexivity ..| | exact Rp| exact Hn| exact Rpl| exact FOK]); [right; reflexivity| left; exact HM].
Qed.
End A_MATCHG.
