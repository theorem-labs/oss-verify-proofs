(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                              md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens2A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens2A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 3d76d5c6c922b8c9edb028be1b942ce2 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_a_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_infl_a_lenlens1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_c_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_TABLE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateSafeOK3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateA_LENLENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_LENLENS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_CODELENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_CODELENS11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_distextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_dist1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_distA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_tableA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenlens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenlensA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_len1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_lenA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_infl_a_codelens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_infl_a_codelens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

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
Local Ltac sp_on := idtac.
Local Ltac sp_lib :=
  first [ LiaTuning.zify_prune_relevant; LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; LiaTuning.zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | LiaTuning.zify_prune; Zify.zify; (xlia zchecker) | Zify.zify; (xlia zchecker) ].
Local Ltac Lia.lia ::=
  first [ solve [ sp_on; sp_c1; sp_lib ]
        | solve [ sp_on; sp_c2; sp_lib ]
        | sp_lib ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_neg; Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.StoreFast.zify_prune_plain; Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sep :=
  lazymatch goal with
  | XO : ix_ok ?X, XSt : ix_lo ?X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
    XNi : (0 < il_NI _ \/ _) /\ _, SEPNI : il_S _ + 112 <= il_NI _ \/ _, SEPNO : il_S _ + 112 <= il_NO _ \/ _,
    XSEP : (il_S _ + 112 <= il_As _ \/ _) /\ _ |- _ =>
      let A1 := fresh "A" in let A2 := fresh "A" in
      pose proof (xo_os _ XO) as A1; pose proof (xo_is _ XO) as A2; hnf in A1; hnf in A2;
      clear - XSt XLay XAs XNo XNi SEPNI SEPNO XSEP A1 A2;
      repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia ]
  end.
Local Ltac islia ::=
  first [ exact I
        | solve [ sp_on; sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Section A_CL2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition PC_CL_RC : Z := 0xa0bd0.
Definition PC_CL_R : Z := 0xa0bdc.
Definition PC_CL_RX : Z := 0xa0c20.

(* [A14] g-residue 11-11: the repeat fill at 1.4 (as Z_infl_a_codelens2A.CLR): a7 = the index (state have), a3 = the count,
   t2 = the value; the lens base is reloaded from +400 every step; the rest is CLK. next lives in the frame's +496, so every
   frame here pins it (Some). *)
Definition CLR (X : ictx) (s : inflate_state) (r : iregs) (i cnt v : Z) (q : iscrh) : Prop :=
  h17 q = wz i /\ h13 q = wz cnt /\ h7 q = wz v
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r)
  /\ CLK X s r q.

(* [A14] a register change keeps any next pin (the pin names the frame witness's next, not the frame register's) *)
Lemma IMEMc_regsS : forall nl o X s c r r' (m : mem), IMEMc nl o X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_left r' = ir_left r ->
  IMEMc nl o X (mkW s c r') m.
Proof.
  intros nl o X s c r r' m (HF & HR) E22 E2 E3 E4 E5. unfold IMEMc, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (r0 & j0 & j512 & j520 & ((F1 & F2 & F3 & F4) & F5) & HF). exists r0, j0, j512, j520.
  rewrite E22, E2, E3, E4, E5. split; [split; [repeat split; assumption| destruct o; exact F5]| exact HF].
Qed.

Lemma ILOOPc_regsS : forall nl o X s c r r' Σ pc q ms, ILOOPc RT nl o X (mkW s c r) Σ pc q ms ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_left r' = ir_left r ->
  ILOOPc RT nl o X (mkW s c r') Σ pc q ms.
Proof.
  intros nl o X s c r r' Σ pc q ms (m & E & HM & HA) E22 E2 E3 E4 E5. exists m. split; [exact E|]. split; [| exact HA].
  eapply IMEMc_regsS; [exact HM| assumption..].
Qed.

Lemma clG_rep_hd : forall X s c r r1 r2 Σ q ms,
  let here := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  let val := code_val here in let nb := cl_nb val in
  let r3 := ddrop r2 (code_bits here) in
  let len := (if val =? 16 then arr_get (is_lens s) (is_have s - 1) else 0) in
  let copy := cl_base val + BITSv (ir_hold r3) nb in
  let r4 := ddrop r3 nb in
  ILOOPc RT (is_nlen s) (Some (ir_next r2)) X (mkW s c r2) Σ (cl_pcx val) q ms -> cl_QN X s r r1 r2 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  ir_in r2 = ir_in r -> ir_out r2 = ir_out r -> ir_ret r2 = ir_ret r -> ir_put r2 = ir_put r -> ir_left r2 = ir_left r ->
  code_bits here + nb <= ir_bits r2 <= 63 -> 0 <= ir_hold r2 < 2^64 -> 0 <= ir_have r2 < 2^32 -> 16 <= val ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s <= is_nlen s + is_ndist s -> is_nlen s + is_ndist s <= 320 ->
  (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) i <= 15) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> 0 <= ir_next r2 ->
  evt asegs (fun ms' =>
    if (val =? 16) && (is_have s =? 0) then IHEAD RT X (cl_bad s c r3) Σ ms'
    else exists q', ILOOPc RT (is_nlen s) (Some (ir_next r4)) X (mkW s c r4) Σ PC_CL_RC q' ms' /\ CLR X s r4 (is_have s) copy len q') ms.
Proof using RT AF.
  intros X s c r r1 r2 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms.
  cbv zeta. intros HL HQ XO HS HP EI EO ER EP EL RB2 RH2 RHV2 V16 LL RHV RNN HLs RPUT RN2.
  unfold cl_QN in HQ. hred_in HQ.
  destruct HQ as (E6 & E27 & E20 & E13 & E17 & D29 & E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E12).
  subst x6 x27 x20 x13 x17 x5 x16 x15 x14 x26 x1 x10 x30 x12.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r2) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI.
  zhide.
  set (cb := code_bits e) in *.
  assert (Rnb : 2 <= cl_nb (code_val e) <= 7) by (unfold cl_nb; destruct (code_val e =? 16); [lia|]; destruct (code_val e =? 17); lia).
  destruct (Z_infl_a_dist.ddrop_facts' r2 cb ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  set (r3 := ddrop r2 cb) in *.
  destruct (Z_infl_a_dist.ddrop_facts' r3 (cl_nb (code_val e)) ltac:(lia) ltac:(lia) F7) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  pose proof (BITSv_range (ir_hold r3) (cl_nb (code_val e)) ltac:(lia) ltac:(lia)) as RBV.
  assert (P7 : 2 ^ cl_nb (code_val e) <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia). change (2 ^ 7) with 128 in P7.

  unfold cl_pcx.
  destruct (Z.eqb_spec (code_val e) 16) as [V1|V1].
  {
    unfold cl_nb, cl_base in *. rewrite ?(proj2 (Z.eqb_eq _ _) V1) in *. cbn [andb]. unfold PC_CL_N16. clear D29.
    assert (EV : Z.land (ir_hold r3) 3 = BITSv (ir_hold r3) 2) by (rewrite BITSv_land by lia; reflexivity).
    (* [A14] 1.4 N16 (       ): srl s4,s4,a3; subw s3,t1,a3; bnez a7 *)
    zs. rewrite (land63_small cb) by lia. zs.
    zs. br_cases K.
    2:{
      replace (is_have s =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      (*                    (have 0): strm->msg (       ), state->mode := BAD (       ), the homes, j DISPATCH (+504 dirty: IHEAD) *)
      zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
      zs. zs. zs. if_false. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs. zs. zs.
      apply evt_done. unfold cl_bad. subst r3 cb. unfold ddrop.
      eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      unfold iset_mode; ired. unfold icset_msg; ired.
      ma_close_imemJ_C RT AF m c. }
    replace (is_have s =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    (*                      ; sll; srl; ld a3,400; add a1,a3,a1; srl a3,a1,3; add a3,s5; lb a3; ld t6,464; bnez a3 *)
    zs. zs. zs. rewrite (shl32_shr31' (is_have s + -1)) by lia. zs. zs.
    zs. zs. zs. zs.
    zs. if_false.
    pose proof Gl as Gl'. unfold ilens, u16arr in Gl'.
    replace (il_As (ix_L X) + 168 + 2 * (is_have s + -1)) with (il_As (ix_L X) + 168 + 2 * (is_have s - 1)) by lia.
    ld16 Gl' (is_lens s) 320 (il_As (ix_L X) + 168) (is_have s - 1) ltac:(pose proof (HLs (is_have s - 1) ltac:(lia)); lia). clear Gl'.
    (* lhu t2 (above); and a3,s4,3; add a3,3; srl s4,s4,2; addw s3,-2; j RC *)
    zs. rewrite EV. zs. zs. zs. zs.
    apply evt_done. eexists. split.
    - eapply ILOOPc_intro; try reflexivity; [| exact HA]. eapply IMEMc_regsS; [exact HMEM| subst r3 cb; unfold ddrop; ired; congruence..].
    - unfold CLR, CLK. hred. subst r3 cb. unfold ddrop. ired. repeat split; try reflexivity; ireg. }

  rewrite ?(proj2 (Z.eqb_neq _ _) V1) in D29. destruct D29 as (E29 & E31). subst x29 x31.
  unfold cl_nb, cl_base in *. rewrite ?(proj2 (Z.eqb_neq _ _) V1) in *. cbn [andb].
  destruct (Z.eqb_spec (code_val e) 17) as [V2|V2].
  -
    rewrite ?(proj2 (Z.eqb_eq _ _) V2) in *. unfold PC_CL_N17.
    assert (EV : Z.land (ir_hold r3) 7 = BITSv (ir_hold r3) 3) by (rewrite BITSv_land by lia; reflexivity).
    (* [A14] 1.4 N17 (       ): li t2,0; srl a1,s4,a3; subw s3,t1,a3; and a3,a1,7; srl s4,a1,3; add a3,3; addw s3,-3;
                ; sd t4,496(s1) (next into the frame); then RC *)
    zs. zs. rewrite (land63_small cb) by lia. zs. zs. rewrite EV. zs. zs. zs. zs. zs.
    apply evt_done. eexists. split.
    + eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]. subst r3 cb. unfold ddrop. ired. ma_close_imemcS RT AF m c.
    + unfold CLR, CLK. hred. subst r3 cb. unfold ddrop. ired. repeat split; try reflexivity; ireg.
  -
    rewrite ?(proj2 (Z.eqb_neq _ _) V2) in *. unfold PC_CL_N18.
    assert (EV : Z.land (ir_hold r3) 127 = BITSv (ir_hold r3) 7) by (rewrite BITSv_land by lia; reflexivity).
    (* [A14] 1.4 N18 (       ): li t2,0; srl a1,s4,a3; subw s3,t1,a3; and a3,a1,127; srl s4,a1,7; add a3,11; addw s3,-7;
       sd t4,496(s1); then RC *)
    zs. zs. rewrite (land63_small cb) by lia. zs. zs. rewrite EV. zs. zs. zs. zs.
    apply evt_done. eexists. split.
    + eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]. subst r3 cb. unfold ddrop. ired. ma_close_imemcS RT AF m c.
    + unfold CLR, CLK. hred. subst r3 cb. unfold ddrop. ired. repeat split; try reflexivity; ireg.
Qed.

Lemma clG_rep_ck : forall X s c r Σ i cnt v q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_RC q ms -> CLR X s r i cnt v q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= i <= 320 -> 0 <= cnt <= 138 -> 0 <= is_nlen s + is_ndist s <= 320 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' =>
    if is_nlen s + is_ndist s <? i + cnt then IHEAD RT X (cl_bad s c r) Σ ms'
    else exists q', ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_R q' ms' /\ CLR X s r i cnt v q') ms.
Proof using RT AF.
  intros X s c r Σ i cnt v [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP Ri Rc Rnn RPUT.
  unfold CLR, CLK in HQ. hred_in HQ.
  destruct HQ as (E17 & E13 & E7 & E19 & E27 & E20 & E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_CL_RC.
  (* [A14] 1.4 RC (       ): addw a1,a3,a7; bgeu a5,a1 -> R; else           (the repeat BAD) *)
  zs. zs. br_cases K.
  - replace (is_nlen s + is_ndist s <? i + cnt) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold CLR, CLK. hred. repeat split; try reflexivity; ireg.
  - replace (is_nlen s + is_ndist s <? i + cnt) with true by (symmetry; apply Z.ltb_lt; lia).
    (*                   : strm->msg (       ), state->mode := BAD (       ), the homes, j DISPATCH (+504 dirty: IHEAD) *)
    zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. if_true. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. unfold cl_bad.
    eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired.
    ma_close_imemJ_C RT AF m c.
Qed.

Lemma clG_rep_body : forall X s c r Σ i cnt v q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_R q ms -> CLR X s r i cnt v q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= i -> 1 <= cnt <= 138 -> i + cnt <= 320 -> 0 <= v < 16 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q',
     ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW (iset_lens s (arr_set (is_lens s) i v)) c r) Σ (if cnt - 1 =? 0 then PC_CL_RX else PC_CL_R) q' ms'
     /\ CLR X (iset_lens s (arr_set (is_lens s) i v)) r (i + 1) (cnt - 1) v q') ms.
Proof.
  intros X s c r Σ i cnt v [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL Ri Rc Ric Rv RPUT.
  unfold CLR, CLK in HQ. hred_in HQ.
  destruct HQ as (E17 & E13 & E7 & E19 & E27 & E20 & E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ll_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ll_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ll_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_llW RT X Σ XO HS)]. }
  unfold ll_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16.
  zhide. unfold PC_CL_R.
  (* [A14] 1.4 R (       ): sll a1,a7,32; srl a1,31; ld t1,400; add a1,t1,a1; srl t1,a1,3; add t1,s5; lb t1; bnez t1;
     addw a3,-1; sh t2,0(a1); addw a7,1; bnez a3 -> R; j RX *)
  zs. zs. rewrite (shl32_shr31' i) by lia. zs. zs. zs. zs. zs. zs. if_false.

  zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
  st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) i v ltac:(reflexivity).
  clear XOS XSEP.
  assert (ARR' : iarrs (iset_lens s (arr_set (is_lens s) i v))) by (unfold iarrs in *; ired; rewrite ?arr_len_set; exact ARR).
  clear ARR. rename ARR' into ARR.
  zs. zs. br_cases K.
  - replace (cnt - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLR, CLK. hred. ired. repeat split; try reflexivity; ireg. }
    unfold iset_lens; ired. ma_close_imemc RT AF m c.
  - replace (cnt - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    zs. apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLR, CLK. hred. ired. repeat split; try reflexivity; ireg. }
    unfold iset_lens; ired. ma_close_imemc RT AF m c.
Qed.

Lemma fill_S' : forall n a i v, fill (S n) a i v = fill n (arr_set a i v) (i + 1) v.
Proof. intros. reflexivity. Qed.

Lemma clG_rep_loop : forall n X s c r Σ i cnt v q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_R q ms -> CLR X s r i cnt v q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= i -> cnt = Z.of_nat n -> (0 < n)%nat -> cnt <= 138 -> i + cnt <= 320 -> 0 <= v < 16 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q', ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW (iset_lens s (fill n (is_lens s) i v)) c r) Σ PC_CL_RX q' ms'
     /\ CLR X (iset_lens s (fill n (is_lens s) i v)) r (i + cnt) 0 v q') ms.
Proof using RT AF.
  induction n as [|n IH]; intros X s c r Σ i cnt v q ms HL HQ XO HS HP LL Ri Ec Hn Rc Ric Rv RPUT; [lia|].
  rewrite fill_S'.
  eapply evt_cut; [exact (clG_rep_body X s c r Σ i cnt v q ms HL HQ XO HS HP LL Ri ltac:(lia) Ric Rv RPUT)|].
  intros ms1 (q1 & H1 & HQ1).
  destruct (Z.eqb_spec (cnt - 1) 0) as [E|NE].
  - assert (n = 0)%nat as -> by lia. cbn [fill]. apply evt_done. exists q1. replace (i + cnt) with (i + 1) by lia. replace 0 with (cnt - 1) by lia.
    split; assumption.
  - replace (i + cnt) with (i + 1 + (cnt - 1)) by lia.
    refine (IH X (iset_lens s (arr_set (is_lens s) i v)) c r Σ (i + 1) (cnt - 1) v q1 ms1 H1 HQ1 XO HS _ _ _ _ _ _ _ Rv RPUT).
    + exact HP.
    + cbn [is_lens iset_lens]. rewrite arr_len_set. exact LL.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
Qed.

Lemma clG_rep_tl : forall X s c r Σ t v q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_RX q ms -> CLR X s r t 0 v q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= t <= 320 -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q',
     if t <? is_nlen s + is_ndist s
     then ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW (iset_have s t) c r) Σ PC_CL_B q' ms' /\ CLB X (iset_have s t) r t q'
     else ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW (iset_have s t) c r) Σ PC_CL_X q' ms' /\ CLX X (iset_have s t) r q') ms.
Proof using RT AF.
  intros X s c r Σ t v [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP Rt RNL RND RPUT.
  unfold CLR, CLK in HQ. hred_in HQ.
  destruct HQ as (E17 & E13 & E7 & E19 & E27 & E20 & E5 & E16 & E15 & E14 & E26 & E1 & E10 & E30 & E31 & E12). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_CL_RX.
  (* [A14] 1.4 RX (       ): lb a1,0(a4); bnez a1; ld a1,208; sw a7,0(a1) (state have); mv t4,a7;
     T (       ): mv t2,s11; ld t3,496 (next from the frame); bltu t4,a5 -> B; j X *)
  zs. zs. if_false. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. zs. zs. zs. br_cases K.
  - replace (t <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLB, CLK. hred. ired. repeat split; try reflexivity; ireg. }
    unfold iset_have; ired. ma_close_imemc RT AF m c.
  - replace (t <? is_nlen s + is_ndist s) with false by (symmetry; apply Z.ltb_ge; lia).
    zs. apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLX. hred. ired. repeat split; try reflexivity; ireg. }
    unfold iset_have; ired. ma_close_imemc RT AF m c.
Qed.

End A_CL2.

Section A_CL2b.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [A14] 1.4: frames pin next (Some); the BAD exits reach DISPATCH with +504 dirty, so they post the dispatch head (IHEAD) *)
Definition CLBPOST (X : ictx) (Σ : rts RT) (res : ares bool) : machine_state -> Prop :=
  match res with
  | ARun true w1 => fun ms' =>
      (exists q, if is_have (w_s w1) <? is_nlen (w_s w1) + is_ndist (w_s w1)
                 then ILOOPc RT (is_nlen (w_s w1)) (Some (ir_next (w_r w1))) X w1 Σ PC_CL_B q ms' /\ CLB X (w_s w1) (w_r w1) (is_have (w_s w1)) q
                 else ILOOPc RT (is_nlen (w_s w1)) (Some (ir_next (w_r w1))) X w1 Σ PC_CL_X q ms' /\ CLX X (w_s w1) (w_r w1) q)
      /\ PATG X w1
  | ARun false w1 => fun ms' => IHEAD RT X w1 Σ ms' /\ PATG X w1
  | ALeave w' => fun ms' => ILEAVE RT X w' Σ ms' /\ PATG X w'
  | ARet _ _ => fun _ => False
  end.

Lemma clG_rep_run : forall X s c r Σ copy len q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_R q ms -> CLR X s r (is_have s) copy len q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s -> 3 <= copy <= 138 -> is_have s + copy <= 320 -> 0 <= len < 16 ->
  is_mode s = CODELENS -> Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s) -> ISR s -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (CLBPOST X Σ (ARun true (mkW (cl_rep s copy len) c r))) ms.
Proof.
  intros X s c r Σ copy len q ms HL HQ XO HS HP LL Rh Rc Rhc Rlen HM Pf0 Pisr Rnl Rnd RPUT. cbn [CLBPOST w_s w_r].
  rewrite (cl_rep_fill s copy len) by lia. rewrite (wrap16_id len) by lia.
  eapply evt_cut.
  { exact (clG_rep_loop RT AF (Z.to_nat copy) X s c r Σ (is_have s) copy len q ms HL HQ XO HS HP LL Rh ltac:(lia) ltac:(lia) ltac:(lia) Rhc Rlen RPUT). }
  intros ms1 (q1 & H1 & HQ1).
  eapply evt_cut.
  { exact (clG_rep_tl RT AF X (iset_lens s (fill (Z.to_nat copy) (is_lens s) (is_have s) len)) c r Σ (is_have s + copy) len q1 ms1 H1 HQ1 XO HS HP ltac:(lia) Rnl Rnd RPUT). }
  intros ms2 (q2 & H2). apply evt_done. split.
  - exists q2. cbn [is_have is_nlen is_ndist iset_have iset_lens] in *. exact H2.
  - eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0
      | cbn [is_mode iset_have iset_lens]; rewrite HM; unfold CODELENS, FLAGS, HCRC; lia| reflexivity ..| | exact Pisr].
    cbn [is_mode iset_have iset_lens]. rewrite HM. reflexivity.
Qed.

Lemma clG_body : forall X s c r Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_B q ms -> CLB X s r (is_have s) q ->
  ix_ok X -> IΣ RT X Σ -> CL s c r -> PATG X (mkW s c r) -> is_have s < is_nlen s + is_ndist s ->
  decode_okb cl_two s c r (is_lencode s) (is_lenbits s) = true ->
  evt asegs (CLBPOST X Σ (codelens_body (mkW s c r))) ms.
Proof.
  intros X s c r Σ q ms HL HQ XO HS HCL HP LT OKD.
  pose proof HCL as (HC & HR & E & HCm & Hbx & Hnl & Hnd & Hh & HLs & HT & HWF & HWB).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E'|E'] & _)]; [exact Pf| |]; rewrite E in E'; discriminate E').
  clear Pfl.
  pose proof HR as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & _).
  assert (LL : arr_len (is_lens s) = 320) by (destruct HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _); exact L).
  pose proof (Z_infl_a_dist.cpok_ofs_ok _ _ _ _ HT) as CPO.
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- Pout; lia).
  destruct (decode_okb_lvl1 _ _ _ _ _ _ OKD) as [RN D1].
  destruct (dchk 8 c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r) as [rf1|] eqn:HD1; [clear D1| contradiction].
  rewrite codelens_body_eq. change (DECODE1 (is_lencode s) (is_lenbits s)) with (DECODE_k 8 (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits).
  eapply evt_cut; [exact (clG_dec RT AF X s c r rf1 Σ q ms HL HQ XO HS HR HP RN CPO HD1)|].
  intros ms1 [(r1 & q1 & ED & -> & KB & RI & HREGS1 & HPL1 & HJ1 & HQJ)|(r1 & ED & HPL1 & HLV)].
  2:{ rewrite ED. cbn [CLBPOST]. apply evt_done. split; [exact HLV| eapply PATG_pulledA; [exact HP| exact HPL1]]. }
  rewrite ED.
  destruct (Zg_infl_c_kit.decG_r1_facts c r r1 HREGS1 HPL1) as ((Rn1 & Rh1 & Rnh1 & RB1 & RHB1) & EI1 & EO1 & ER1 & EP1 & EL1).
  pose proof (dchk_sound 8 s c _ _ _ r r1 HD1) as SND. cbv zeta in SND. destruct SND as (_ & RN32 & _).
  set (here := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) in *.
  pose proof (code_bits_range here) as RCB. pose proof (code_val_range here) as RCV.
  pose proof (Zg_infl_defs.REGS_hold64 c r1 HREGS1) as RH1.
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_pulledA; [exact HP| exact HPL1]).
  (* [A14] the J walk's frame register goes back to r (the pin keeps r1's next) *)
  assert (HJ : ILOOPc RT (is_nlen s) (Some (ir_next r1)) X (mkW s c r) Σ PC_CL_J q1 ms1) by (eapply ILOOPc_regsS; [exact HJ1| symmetry; assumption..]).

  eapply evt_cut; [exact (clA_J RT AF X s c r r1 Σ q1 ms1 HJ HQJ XO HS RI CPO)|]. intros ms1' (q1' & HJ' & HQV). fold here in HJ'.
  destruct (Z.ltb_spec (code_val here) 16) as [V|V].
  -
    eapply evt_cut; [exact (clG_lit RT AF X s c r r1 Σ q1' ms1' HJ' HQV XO HS HP EI1 EO1 ER1 EP1 EL1 (conj KB (proj2 RB1)) RH1 V LL ltac:(lia) Hnl Hnd RPUT ltac:(lia) Rn1)|].
    intros ms2 (q2 & H2). cbv zeta in H2. fold here in H2. cbn [CLBPOST w_s w_r]. apply evt_done. split.
    + exists q2. unfold cl_lit in *. cbn [is_have is_nlen is_ndist iset_have iset_lens] in *. rewrite (wrap32_id (is_have s + 1)) in * by lia. exact H2.
    + destruct (Z_infl_a_dist.ddrop_facts' r1 (code_bits here) ltac:(lia) ltac:(lia) RH1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
      unfold cl_lit. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0
        | cbn [is_mode iset_have iset_lens]; rewrite E; unfold CODELENS, FLAGS, HCRC; lia| try reflexivity ..]; [| exact Pisr].
      cbn [is_mode iset_have iset_lens]. rewrite E. reflexivity.
  -
    assert (HJn : ILOOPc RT (is_nlen s) (Some (ir_next r1)) X (mkW s c r1) Σ PC_CL_N q1' ms1') by (eapply ILOOPc_regsS; [exact HJ'| assumption..]).
    assert (Rnb0 : 0 <= code_bits here + cl_nb (code_val here) <= 48) by (unfold cl_nb; destruct (code_val here =? 16); [lia|]; destruct (code_val here =? 17); lia).
    eapply evt_cut; [exact (clG_need RT AF X s c r r1 Σ q1' ms1' HJn HQV XO HS HREGS1 HP EL1 KB (proj2 RN32) V)|].
    intros ms2 [(r2 & q2 & EN & HJ2 & HQ2)|(r2 & EN & HLV)].
    2:{ fold here in EN. rewrite EN. cbn [CLBPOST]. apply evt_done. split; [exact HLV|].
        destruct (Zg_infl_defs.NBG_leave_facts c (code_bits here + cl_nb (code_val here)) s r1 r2 HREGS1 Rnb0 EN) as (_ & HPLl & _). eapply PATG_pulledA; [exact HP1| exact HPLl]. }
    fold here in EN. rewrite EN.
    destruct (Zg_infl_defs.NBG_run_facts c (code_bits here + cl_nb (code_val here)) s r1 r2 HREGS1 Rnb0 EN) as (HREGS2 & HPL2 & KB2 & _).
    destruct (Zg_infl_defs.nbG_r1_facts c r1 r2 (code_bits here + cl_nb (code_val here)) HREGS2 HPL2 KB2) as (EI2 & EO2 & ER2 & EP2 & EL2 & RB2 & RH2 & RHV2 & Rn2).
    assert (HP2 : PATG X (mkW s c r2)) by (eapply PATG_pulledA; [exact HP1| exact HPL2]).
    fold here in HJ2.
    assert (EIr : ir_in r2 = ir_in r) by congruence. assert (EOr : ir_out r2 = ir_out r) by congruence.
    assert (ERr : ir_ret r2 = ir_ret r) by congruence. assert (EPr : ir_put r2 = ir_put r) by congruence. assert (ELr : ir_left r2 = ir_left r) by congruence.
    unfold cl_after. cbv zeta. fold here.
    eapply evt_cut; [exact (clG_rep_hd RT AF X s c r r1 r2 Σ q2 ms2 HJ2 HQ2 XO HS HP EIr EOr ERr EPr ELr RB2 RH2 ltac:(lia) V LL
                             ltac:(lia) ltac:(lia) HLs RPUT Rn2)|].
    intros ms3 H3. cbv zeta in H3. fold here in H3.
    set (cb := code_bits here) in *. set (nb := cl_nb (code_val here)) in *.
    set (r3 := ddrop r2 cb) in *. set (copy := cl_base (code_val here) + BITSv (ir_hold r3) nb) in *. set (r4 := ddrop r3 nb) in *.
    assert (Rnb : 2 <= nb <= 7) by (subst nb; unfold cl_nb; destruct (code_val here =? 16); [lia|]; destruct (code_val here =? 17); lia).
    destruct (Z_infl_a_dist.ddrop_facts' r2 cb ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). fold r3 in F1, F2, F3, F4, F5, F6, F7, F8, F9.
    destruct (Z_infl_a_dist.ddrop_facts' r3 nb ltac:(lia) ltac:(lia) F7) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9). fold r4 in G1, G2, G3, G4, G5, G6, G7, G8, G9.
    pose proof (BITSv_range (ir_hold r3) nb ltac:(lia) ltac:(lia)) as RBV.
    assert (P7 : 2 ^ nb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia). change (2 ^ 7) with 128 in P7.
    assert (Rcp : 3 <= copy <= 138) by (subst copy; unfold cl_base; destruct (code_val here =? 16); [lia|]; destruct (code_val here =? 17); lia).
    assert (HP3 : PATG X (mkW s c r3)) by (eapply Zg_infl_defs.PATG_regs; [exact HP2| assumption..]).
    assert (HP4 : PATG X (mkW s c r4)) by (eapply Zg_infl_defs.PATG_regs; [exact HP3| assumption..]).
    assert (BADP : forall rr, PATG X (mkW s c rr) -> PATG X (cl_bad s c rr)).
    { intros rr HPr. unfold cl_bad. eapply Zg_infl_defs.PATG_step; [exact HPr| reflexivity| reflexivity| reflexivity| exact Pf0
        | cbn [is_mode iset_mode]; unfold BAD, FLAGS, HCRC; lia| try reflexivity ..]; exact Pisr. }
    revert H3. destruct (Z.eqb_spec (code_val here) 16) as [V16|NV16]; [destruct (Z.eqb_spec (is_have s) 0) as [H0|H0]|]; cbn [andb]; intros H3.
    1:{ cbn [CLBPOST]. apply evt_done. split; [exact H3| apply BADP; exact HP3]. }
    all: destruct H3 as (q3 & HL3 & HQ3).
    all: assert (RPUT4 : 0 <= ir_put r4 <= Z.of_nat (length (ix_rest0 X))) by (rewrite G4, F4, EPr; exact RPUT).
    all: eapply evt_cut; [exact (clG_rep_ck RT AF X s c r4 Σ (is_have s) copy _ q3 ms3 HL3 HQ3 XO HS HP4 ltac:(lia) ltac:(lia) ltac:(lia) RPUT4)|].
    all: intros ms4 H4; revert H4; destruct (Z.ltb_spec (is_nlen s + is_ndist s) (is_have s + copy)) as [OV|OV]; intros H4.
    1,3: cbn [CLBPOST]; apply evt_done; split; [exact H4| apply BADP; exact HP4].
    all: destruct H4 as (q4 & HL4 & HQ4).
    + pose proof (HLs (is_have s - 1) ltac:(lia)) as RL.
      exact (clG_rep_run X s c r4 Σ copy _ q4 ms4 HL4 HQ4 XO HS HP4 LL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E Pf0 Pisr Hnl Hnd RPUT4).
    + exact (clG_rep_run X s c r4 Σ copy _ q4 ms4 HL4 HQ4 XO HS HP4 LL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbv iota; lia) E Pf0 Pisr Hnl Hnd RPUT4).
Qed.

Definition CLPOST (X : ictx) (Σ : rts RT) (res : ares unit) : machine_state -> Prop :=
  match res with
  | ARun _ w1 => fun ms' =>
      (if is_mode (w_s w1) =? BAD then IHEAD RT X w1 Σ ms'
       else exists q, ILOOPc RT (is_nlen (w_s w1)) (Some (ir_next (w_r w1))) X w1 Σ PC_CL_X q ms' /\ CLX X (w_s w1) (w_r w1) q)
      /\ PATG X w1
  | ALeave w' => fun ms' => ILEAVE RT X w' Σ ms' /\ PATG X w'
  | ARet _ _ => fun _ => False
  end.

Lemma clG_loop : forall k X s c r Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_B q ms -> CLB X s r (is_have s) q ->
  ix_ok X -> IΣ RT X Σ -> CL s c r -> PATG X (mkW s c r) -> is_have s < is_nlen s + is_ndist s -> clw_chk k s c r = true ->
  is_nlen s + is_ndist s - is_have s <= Z.of_nat k ->
  evt asegs (CLPOST X Σ (codelens_while k (mkW s c r))) ms.
Proof.
  induction k as [|k IH]; intros X s c r Σ q ms HL HQ XO HS HCL HP LT CHK RK; [cbn [Z.of_nat] in RK; lia|].
  rewrite RefInflateA_CODELENS1.codelens_while_S. cbn [clw_chk] in CHK.
  replace (is_have s <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (is_have s <? is_nlen s + is_ndist s) with true in CHK by (symmetry; apply Z.ltb_lt; lia).
  apply andb_prop in CHK. destruct CHK as [OKD CHK].
  pose proof (codelens_body_spec c s r HCL LT) as BS.
  eapply evt_cut; [exact (clG_body X s c r Σ q ms HL HQ XO HS HCL HP LT OKD)|]. intros ms1 H1.
  destruct (codelens_body (mkW s c r)) as [[|] [s1 c1 r1] | w' | rc w']; cbn [CLBPOST w_s w_r] in H1.
  - destruct BS as (-> & HCL1 & Hlt1 & Hb1 & En1 & Ed1 & _ & Ep1). destruct H1 as ((q1 & H1') & HP1).
    pose proof HCL1 as (HC1 & HR1 & E22 & HCm1 & Hbx1 & Hnl1 & Hnd1 & Hh1 & _).
    destruct (Z.ltb_spec (is_have s1) (is_nlen s1 + is_ndist s1)) as [LT1|GE1].
    + destruct H1' as (HL1 & HQ1).
      exact (IH X s1 c r1 Σ q1 ms1 HL1 HQ1 XO HS HCL1 HP1 LT1 CHK ltac:(rewrite Nat2Z.inj_succ in RK; lia)).
    + destruct H1' as (HL1 & HQ1).
      rewrite RefInflateA_CODELENS1.codelens_while_stop by lia. cbn [CLPOST w_s w_r]. rewrite E22. change (CODELENS =? BAD) with false.
      apply evt_done. split; [exists q1; split; assumption| exact HP1].
  - destruct BS as (HM1 & _). cbn [CLPOST w_s w_r]. rewrite HM1. change (BAD =? BAD) with true. apply evt_done. exact H1.
  - apply evt_done. cbn [CLPOST]. exact H1.
  - destruct BS.
Qed.

Lemma clG_while : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_CODELENS q ms -> CLE X r q ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) -> is_mode s = CODELENS ->
  evt asegs (CLPOST X Σ (codelens_while 321 (mkW s c r))) ms.
Proof.
  intros X s c r Σ q ms HL HQ XO HS HW HA HP HM.
  pose proof (codelens_facts s c r HW HA HM) as (HCL & Hlt & _).
  pose proof (WINV_codelens_okb s c r HW HA HM) as OKB. unfold codelens_okb in OKB. cbn [w_s w_c w_r] in OKB.
  apply andb_prop in OKB. destruct OKB as [OKB _]. apply andb_prop in OKB. destruct OKB as [Rnd CHK]. apply Z.leb_le in Rnd.
  pose proof HCL as (HC & HR & E & HCm & Hbx & Hnl & Hnd' & Hh & HLs & HT & _).
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_rest0] in Pout.
  pose proof HR as (_ & _ & _ & Rp & Rl & Rpl & _).
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- Pout; lia).
  destruct (decode_okb_lvl1 _ _ _ _ _ _ ltac:(cbn [clw_chk] in CHK; replace (is_have s <? is_nlen s + is_ndist s) with true in CHK by (symmetry; apply Z.ltb_lt; lia); apply andb_prop in CHK; exact (proj1 CHK))) as [RN _].
  eapply evt_cut; [exact (clG_entry RT AF X s c r Σ q ms HL HQ XO HS HP ltac:(lia) Hnl Hnd' RN (Z_infl_a_dist.cpok_ofs_ok _ _ _ _ HT) RPUT)|]. intros ms1 (q1 & H1).
  replace (is_have s <? is_nlen s + is_ndist s) with true in H1 by (symmetry; apply Z.ltb_lt; lia).
  destruct H1 as (HL1 & HQ1).
  exact (clG_loop 321 X s c r Σ q1 ms1 HL1 HQ1 XO HS HCL HP Hlt CHK ltac:(cbn; lia)).
Qed.
End A_CL2b.
