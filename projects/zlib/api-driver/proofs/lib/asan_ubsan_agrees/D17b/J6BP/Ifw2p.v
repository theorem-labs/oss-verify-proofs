(*         (ZIB_P P-IFW): J6P/If6_2p's inner sections over IfwCtxp.iff_pre_w (the state's strm and next fields free) at any fixed tables LFX / DFX: J6B/Ifw2's construction (          's           +              ) on P (            ).  Top-level definitions stay J6P's. *)
(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_2 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import If6_2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IfwCtxp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import Ifw1p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Ifw2p () := KReplay.lz_vm "##w3I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>3na!t'$5stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u=G1!u=25Logic2eq00C8!u5[PropExec4getrK!wyD1!wy>Z!wT/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp\3J6S:InffastCtx6MEMINV!y5\4D17b2DP5DPImg5psegs!z&s7arr_len!s~l<InflateState9ic_outbuf!u{a3J6P9InflCtx6p:msg6p_addr!wq\4J6BP7IfwCtxp:FINV_map_Z!xjk3FF1!tki9MEMI_FINV!}y83and00C56Stdlib6ZArith6BinInt1Z2le!|JA;bv_unsigned!sl>t!sB<3addC!th8notK!#6;B2!x0sS!tw=eqb!|Ms8MSG_NULL!#;T<bool!#:L?Z01!tesJMSG_incorrect_header_check!t9sNMSG_unknown_compression_method!t=sG!uP%valid_window_size!t6sL!uM/!v^&flags_set!uKx!wk'rc_mismatch!t6sF!v[/block_typ!vZtP!t5/store!t<'length!#:csWMSG_too_many!t3&_or_distance_symbols!y;x!u_'code!uW'!y;wM!x'0it!u^'repea!t<tU!uQ4missing_end_of!x?%!tDsO!tD/literal!vr~eI!t>/!yD'!t8x!uP>!v}$!uP~!uP,!t8xQ!t88too_far_ba!y<uH!#:|0data!#:zx!#<51!wu'!t9w7MSG_ERR!s~s;Z_NEED_DICT!t&s<Z_STREAM_END!v/tZ_ERRNO!s~s>!u',RROR!v2vDATA!t'y;Z_MEM!t&|BUF!t&%!#F'?3!#H/<pow!sC<>pow_pos_nonneg!u5l!#P~/:is_lenbitsI!#VL<!#MD<:pow!to~te7is_bits!t+y;is_distbits!#N8;!#`M$1I4!uz&9micromega:ZM!s1';!v7%!th$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#NE<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_soundK!#b[:1K!#S>@1!t:A=!t:0C!zG<4findC<!}&Z4D17b4J6BP5Ifw2p3FXG4Walk7blk_MSG!#e29x00I!#e2Z6CatSim6msteps!#e{gmks!#FU\!#_m$D6P6Segs6p7s6p_rom!tf\7CatExec6wbytes!#if:?!s<26BvBase=Z_to_le_!sc$!y[<3nat!#h#3!sE21!#72x3BAD!#ha^9!#ha$Tac6reg_in!#7wA2!|XB2!xibJ6P6If6_2p7brk_mem!#`jC1!}$u8!}$$ODE!#bP78eq_ind_r!zT]StoreOk<!zT%_grows!#4l9x!#4l3!#eh,1C!~Xb<!~X%_trans".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {LFX DFX : Z}.
Variable C : iff_pre_w DPImg.psegs LFX DFX ROD6P_LO ROD6P_HI IMG6P_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6p sp ZP S I0 P0 WB X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV DPImg.psegs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrP.img_hi <= sp := proj1 (ifp_sp C).   (* [comment removed for export] *) Let Hsp1 : sp + 112 < 2 ^ 63 := proj2 (ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (ifp_ZP C).
Let HS0 : 0 < S := proj1 (ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (ifp_S C).
Let HI0 : 0 <= I0 := proj1 (ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
Let Hd_spZ := ifp_d_spZ C. Let Hd_spS := ifp_d_spS C. Let Hd_spI := ifp_d_spI C. Let Hd_spP := ifp_d_spP C. Let Hd_spW := ifp_d_spW C.
Let Hd_PZ := ifp_d_PZ C. Let Hd_PS := ifp_d_PS C. Let Hd_PI := ifp_d_PI C. Let Hd_PW := ifp_d_PW C.
Let Hd_ZS := ifp_d_ZS C. Let Hd_ZI := ifp_d_ZI C. Let Hd_ZW := ifp_d_ZW C. Let Hd_SI := ifp_d_SI C. Let Hd_SW := ifp_d_SW C.
Let Hmap_sp := ifp_map_sp C. Let Hmap_P := ifp_map_P C. Let Hmap_Z := ifp_map_Z C. Let Hmap_S := ifp_map_S C.
Let Hnin0 : 0 <= ic_next_in c := proj1 (proj1 (ifp_r_in C)). Let Hnin1 : ic_next_in c <= IN := proj2 (proj1 (ifp_r_in C)).
Let Hain0 : 0 <= ic_avail_in c := proj1 (proj2 (ifp_r_in C)). Let Hain1 : ic_avail_in c < 2 ^ 32 := proj2 (proj2 (ifp_r_in C)).
Let Hnout0 : 0 <= ic_next_out c := proj1 (ifp_r_out C). Let Haout0 : 0 <= ic_avail_out c := proj1 (proj2 (ifp_r_out C)).
Let Hroom : ic_next_out c + ic_avail_out c <= ON := proj2 (proj2 (ifp_r_out C)).
Let Hbeg0 : 0 <= ir_out r - ic_avail_out c := proj1 (ifp_r_start C). Let Hbeg1 : ir_out r - ic_avail_out c <= ic_next_out c := proj2 (ifp_r_start C).
Let HON : ON < 2 ^ 32 := ifp_r_room C.
Let Hhold0 : 0 <= is_hold s := proj1 (ifp_r_hold C). Let Hhold1 : is_hold s < 2 ^ is_bits s := proj2 (ifp_r_hold C).
Let Hbits0 : 0 <= is_bits s := proj1 (ifp_r_bits C). Let Hbits1 : is_bits s < 64 := proj2 (ifp_r_bits C).
Let Hwsize0 : 0 <= is_wsize s := proj1 (proj1 (ifp_r_w C)). Let Hwsize1 : is_wsize s < 2 ^ 31 := proj2 (proj1 (ifp_r_w C)).
Let Hwhave0 : 0 <= is_whave s := proj1 (proj1 (proj2 (ifp_r_w C))). Let Hwhave1 : is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (ifp_r_w C))).
Let Hwnext0 : 0 <= is_wnext s := proj1 (proj2 (proj2 (ifp_r_w C))). Let Hwnext1 : is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (ifp_r_w C))).
Let Hlenbits0 : 0 <= is_lenbits s := proj1 (proj1 (ifp_r_lb C)). Let Hlenbits1 : is_lenbits s <= 15 := proj2 (proj1 (ifp_r_lb C)).
Let Hdistbits0 : 0 <= is_distbits s := proj1 (proj2 (ifp_r_lb C)). Let Hdistbits1 : is_distbits s <= 15 := proj2 (proj2 (ifp_r_lb C)).
Let Hsane0 : 0 <= is_sane s := proj1 (ifp_r_sane C). Let Hsane1 : is_sane s < 2 ^ 31 := proj2 (ifp_r_sane C).
Let Hlmask0 : 0 <= x_lmask X := proj1 (ffx_lmask_range C). Let Hlmask1 : x_lmask X < 65536 := proj2 (ffx_lmask_range C).
Let Hdmask0 : 0 <= x_dmask X := proj1 (ffx_dmask_range C). Let Hdmask1 : x_dmask X < 65536 := proj2 (ffx_dmask_range C).
Let Hlast0 : 0 <= x_last X := proj1 (ffx_last_range C). Let Hlast1 : x_last X <= IN + 2 ^ 32 := proj2 (ffx_last_range C).
Let Hend0 : 0 <= x_end X := proj1 (ffx_end_range C). Let Hend1 : x_end X <= ON + 2 ^ 32 := proj2 (ffx_end_range C).
Let Hxbeg0 : 0 <= x_beg X := proj1 (ffx_beg_range C). Let Hxbeg1 : x_beg X <= ic_next_out c := proj2 (ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (dc_bounds C)).
Let Hhold64 : is_hold s < 2 ^ 64 := hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ is_lenbits s := proj1 (lenbits_pow C). Let Hpow_lb1 : 2 ^ is_lenbits s <= 32768 := proj2 (lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ is_distbits s := proj1 (distbits_pow C). Let Hpow_db1 : 2 ^ is_distbits s <= 32768 := proj2 (distbits_pow C).
Let Hlmask_eq : x_lmask X = 2 ^ is_lenbits s - 1 := ffx_lmask_eq C. Let Hdmask_eq : x_dmask X = 2 ^ is_distbits s - 1 := ffx_dmask_eq C.
Let Hbeg_eq : x_beg X = ic_next_out c - (ir_out r - ic_avail_out c) := ffx_beg_eq C.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
(* [comment removed for export] *)
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_L0 : forall SV m ob fin hold bits regs,
  KR regs -> MEMI SV m ob ->
  getr regs 13 = zw (I0 + fin) -> getr regs 11 = zw hold -> getr regs 17 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := refill2 (ic_input c) fin hold bits in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom)
    /\ KR R /\ getr R 13 = zw (I0 + fin') /\ getr R 11 = zw hold' /\ getr R 17 = zw bits'
    /\ (forall r, reg_in r [7; 11; 13; 17; 25; 26]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H13 H11 H17 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  pose proof Hinp_b as Hinb. unfold refill2. clear_layout. clear HM.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    symex DPImg.psegs fastC6p 20%nat [false] [RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (11, EVar 34%nat); (17, EVar 35%nat); (6, ELit 14)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (37%nat, 256); (38%nat, 256)] NoRegions
      [I0; fin; hold; bits; x_lmask X; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_L0a" G end.
    assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8)).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A13; f_equal; lia|].
    split; [rewrite A11, Z0, Z1; f_equal; lia|].
    split; [rewrite A17; f_equal; apply lor_16; lia|].
    split; [fr_weak Hfr|].
    pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)). nia.
  - symex DPImg.psegs fastC6p 20%nat [true] NoReads
      [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (11, EVar 34%nat); (17, EVar 35%nat); (6, ELit 14)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)] NoRegions
      [I0; fin; hold; bits] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 13%bv eq_refl); exact H13|]. split; [rewrite (Hfr 11%bv eq_refl); exact H11|].
    split; [rewrite (Hfr 17%bv eq_refl); exact H17|]. split; [fr_weak Hfr|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_D0 : forall SV m ob hold bits regs,
  KR regs -> MEMI SV m ob ->
  getr regs 11 = zw hold -> getr regs 17 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  let idx := Z.land hold (x_lmask X) in
  let here := code_at s (is_lencode s) idx in
  idx < LCN -> code_bits here <= bits ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom) (mkst R (dl_pc (code_op here)) m s6p_rom)
   /\ KR R /\ getr R 7 = zw (LC + 4 * idx) /\ getr R 25 = zw (code_op here)
   /\ getr R 11 = zw (hold / 2 ^ code_bits here) /\ getr R 17 = zw (bits - code_bits here)
   /\ (forall r, reg_in r [7; 11; 17; 25; 26]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here) /\ 0 <= bits - code_bits here < 64.
Proof.
  intros SV m ob hold bits regs HK HM H11 H17 Hbits Hhold idx here Hidx Hcb.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  assert (Hidx0 : 0 <= idx) by (subst idx; rewrite Hlmask_eq; apply land_ones_range; lia).
  (* [comment removed for export] *)
  pose proof (ctab_read_bits DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + idx * 2 ^ 2 + 1) Htab ltac:(lia) ltac:(lia)) as RDbits.
  pose proof (ctab_read_op DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + idx * 2 ^ 2) Htab ltac:(lia) ltac:(lia)) as RDop.
  assert (K22' : getr regs 22 = zw (x_lmask X)).
  { destruct HK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K22 & _). rewrite K22, Hlmask_eq. apply zw_negmask. lia. }
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here) = hold / 2 ^ code_bits here) by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear Htab HM. unfold dl_pc.
  destruct (Z.eqb_spec (code_op here) 0) as [Hz|Hz].
  - symex DPImg.psegs fastC6p 20%nat [true] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (17, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256)] NoRegions
      [LC; hold; bits; x_lmask X; code_bits here; code_op here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_D0a" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7; f_equal; subst idx; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex DPImg.psegs fastC6p 20%nat [false] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (17, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256)] NoRegions
      [LC; hold; bits; x_lmask X; code_bits here; code_op here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_D0b" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7; f_equal; subst idx; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_LIT : forall SV m ob idx fout regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  getr regs 7 = zw (LC + 4 * idx) -> getr regs 14 = zw (P0 + fout) -> 0 <= fout < ON ->
  let here := code_at s (is_lencode s) idx in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x178)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
   /\ KR R /\ getr R 14 = zw (P0 + (fout + 1))
   /\ (forall r, reg_in r [7; 14; 25]%bv = false -> getr R r = getr regs r)
   /\ MEMI SV m' (arr_set ob fout (wrap8 (code_val here))).
Proof.
  intros SV m ob idx fout regs HK HM Hidx H7 H14 Hfout here.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (ctab_read_val_lo DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (Z.mod_pos_bound (code_val here) 256 ltac:(lia)) as Hvlo.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear Htab.
  symex DPImg.psegs fastC6p 20%nat NoDirs [RVal (EVar 35%nat)]
    [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (14, EAdd (EVar 34%nat) (EVar 36%nat))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 256); (36%nat, 2^32)] NoRegions
    [LC; idx; P0; code_val here mod 256; fout] NoVals F0 F0'
    (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x178)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LIT" G end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (14%bv : reg) as A14.
  split; [rewrite A14; f_equal; lia|].
  split; [fr_weak Hfr|].
  rewrite <- wrap8_mod256. apply (MEMI_store_out1 C); [exact HM | lia | apply wrap8_range].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_D1 : forall m op regs,
  KR regs -> getr regs 25 = zw op -> 0 <= op < 256 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x130)) : word) m s6p_rom) (mkst R (d1_pc op) m s6p_rom)
   /\ KR R /\ getr R 25 = zw op
   /\ (forall r, reg_in r [21; 25; 26]%bv = false -> getr R r = getr regs r).
Proof.
  intros m op regs HK H25 Hop.
  assert (E255 : Z.land op 255 = op) by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. unfold d1_pc.
  destruct (Z.eqb_spec (Z.land op 16) 0) as [H16|H16]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land op 64) 0) as [H64|H64]; cbn [negb].
    + symex DPImg.psegs fastC6p 20%nat [false; false] NoReads [(25, EVar 32%nat)] [(32%nat, 256)] NoRegions [op] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x130)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (25%bv : reg) as A25. split; [rewrite A25, ?E255; reflexivity | fr_weak Hfr].
    + symex DPImg.psegs fastC6p 20%nat [false; true] NoReads [(25, EVar 32%nat)] [(32%nat, 256)] NoRegions [op] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x130)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (25%bv : reg) as A25. split; [rewrite A25, ?E255; reflexivity | fr_weak Hfr].
  - symex DPImg.psegs fastC6p 20%nat [true] NoReads [(25, EVar 32%nat)] [(32%nat, 256)] NoRegions [op] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x130)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (25%bv : reg) as A25. split; [rewrite A25, ?E255; reflexivity | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_L2 : forall SV m ob idx hold bits regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  let here := code_at s (is_lencode s) idx in
  let op := code_op here in
  getr regs 7 = zw (LC + 4 * idx) -> getr regs 25 = zw op -> getr regs 11 = zw hold -> getr regs 17 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> op < 16 ->
  let idx' := code_val here + hold mod 2 ^ op in
  let here' := code_at s (is_lencode s) idx' in
  idx' < LCN -> code_bits here' <= bits ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x144)) : word) m s6p_rom) (mkst R (dl_pc (code_op here')) m s6p_rom)
   /\ KR R /\ getr R 7 = zw (LC + 4 * idx') /\ getr R 25 = zw (code_op here')
   /\ getr R 11 = zw (hold / 2 ^ code_bits here') /\ getr R 17 = zw (bits - code_bits here')
   /\ (forall r, reg_in r [7; 11; 17; 21; 25]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here') /\ 0 <= bits - code_bits here' < 64.
Proof.
  intros SV m ob idx hold bits regs HK HM Hidx here op H7 H25 H11 H17 Hbits Hhold Hop16 idx' here' Hidx' Hcb.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (code_op_range here) as Hop. change (code_op here) with op in Hop.
  pose proof (code_val_range here) as Hval.
  pose proof (Z.mod_pos_bound hold (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  assert (Hidx'0 : 0 <= idx') by (subst idx'; lia).
  pose proof (ctab_read_val DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (code_op_range here') as Hop'. pose proof (code_bits_range here') as Hcbr'.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here') = hold / 2 ^ code_bits here') by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here')).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) op) (-1)) = hold mod 2 ^ op).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear HM. unfold dl_pc.
  destruct (Z.eqb_spec (code_op here') 0) as [Hz|Hz].
  - symex DPImg.psegs fastC6p 24%nat [false] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (25, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat); (5, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [LC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x144)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ (fun _ => msteps _ _ _ /\ _) => idtac | |- ?G => idtac "LEFT_L2a" G end.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex DPImg.psegs fastC6p 24%nat [true] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (25, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat); (5, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [LC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x144)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_MSG : forall m A regs,
  getr regs 10 = zw ZP -> getr regs 5 = zw A -> 0 <= A < 2 ^ 63 ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> m x <> None) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4c0)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4cc)) : word) (wbytes m (zw (ZP + 48)) (Z_to_le_bytes 8 A)) s6p_rom)
   /\ getr R 5 = zw BAD /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  intros m A regs H10 H5 HA WZ. clear_layout.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads [(10, EVar 32%nat); (5, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)] NoRegions
    [ZP; A] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4c0)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|]. symex_reg HR (5%bv : reg) as A5. split; [exact A5 | fr_weak Hfr].
Qed.

Lemma blk_MODE : forall m md regs,
  getr regs 12 = zw S -> getr regs 5 = zw md -> 0 <= md < 2 ^ 31 ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> m x <> None) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4cc)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 md)) s6p_rom)
   /\ (forall r, getr R r = getr regs r).
Proof.
  intros m md regs H12 H5 Hmd WS. clear_layout.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads [(12, EVar 32%nat); (5, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^31)] NoRegions
    [S; md] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4cc)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|]. intros r0. apply Hfr. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma brk_msg : forall SV m ob a regs,
  getr regs 10 = zw ZP -> getr regs 12 = zw S -> MEMI SV m ob -> getr regs 5 = zw (msg6p_addr a) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4c0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (brk_mem m ZP S BAD (Some a)) s6p_rom)
   /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Ifw2p ()) [] "#'CQp%1p%2p%3p%4p%5p'2g0000S10g000PS11Q11g0010S12g001NO2Q12O2O!s<$mS13g002PS14g002nS15Q!s%1g003SS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g0048Q13Q14Q18!sY%>O1S1?pB1000g004ZQ!tX$5nQ!tB$6ZS1@!t9$!t1&AO1S1BQ1=O2S1Cg007?S1DQ!t'$7YS1Ef0g008`S1FQ1Bg009CS1G!sh$A!sh%Hg009aS1Ig00:=S1JQ1BQ1HO2dO3O2g00:`S1Kp,2ZPO1O3Q!t+$Q1Ef1Q!sz$Q!su&5Q1@!te+LO1S1MO1S1NQ1IQ!s{&N!s{&Q1Kp,1SO1O3g00;jg00=9S1Op,3memp,2spg00>F!ur%?^p,1cO1O2S1P!tV$p,1Sp,2P0f6f5f4O:!tc,3!tc-!v:$Q!tN-Q!tN$S1R!tQ$g00A>S1Sf4O1!tY&BU!tQ-p,1c!t=1g00Cf!sB&2P0Q1PO3S1Tf7g00E2S1UQ!u:0!sg5f8f7f6f1O;O9!wj%FBS1Vg00F]S1W!sS$g00G9Q1<f0O2S1X!wI$GcS1YQ1Xg00H?S1Z!sO$!w?-!wE+!wH,[!uK$!s1$\O1O2O2!sp$H\S1]!vM$?f9f1!{?$I5Q!z6%^O3O1!z:%i201xpB1120g00IW!uM@Q1Tf8Q!uuF9!uw$2!uu&Q1VQ1Wp,1SQ1XO2Q!uY$Q1Z!s8%G!uP1!s/%\!uL'!s$&!uM$S1_Q!uK+:f1O1Q!uA/!u<+JhS1`!ws$KE!v'$L^S1aQ1a!tW%g00M>S1b!s7$2f0Q!s1'Q1`f9g00M\S1cO2!ti'@!w;-@!tx1!s8%!~S$dO1S1eO1S1fO1S1gO1S1h!u<21S1i!t91OGS1jO2S1k!t<$!t3/@!v01@Q!t+%l!sp'm!t%3n!t%1Q6S1o!u<,!yQ/!uE/!s5%!u4$p!sp'qO1S1rO1S1s!t11t!t11R^S1u!t1&@!vJ:!s2+:O1S1vO1S1wO1S1x!u51!t-%y!t-1TKS1z!t-,@!u9:!v1+{!sv3|!sv1V3S1}!sv6!v=+q!ta5~!si1WZS20!vt65!tm4vO1S21O1S22!s|3O1S23!s~1YKS24!ti0!xh/!t//!wl$S25!s{76!s{1[CS27!{/3!ui2!s%/@!#:=%!s$;S28!t/1]0S29!vo3!t/42!se+:!sv3;!sv1^^S2<!yg0!w#2!|`52=!si1`TS2>!yJ9!vd/wO1S2?!st3O1S2@!sv1bDS2A!x_0!w_2@Q1g!sb'B!sq1C!sq1cnS2D!z=<!s8+fO1S2EO1S2F!tl5G!sy1e^S2H!wG9!s2'!u\9I!sn1gHS2J!~$3!s/'!w}5K!sd1i:S2L!y~9@Q!#4W32M!sd1jcS2N!w$3!tS+r!sd3O!sd1lNS2Pg00mfS2QO1!~<?@Q!|D9R!sx-Q!ss$oBS2S!ss2!sy/!#3o22T!si310_S2U!si/!uN/!#6U02V!sd427S2W!sd+!{n5!s%%!#6B62X!ss43VS2Y!ss/!v<7!#4T8Z!ss453S2[!th5!s%-!zu7\!sn46OS2]!w%>!sq%E!tc7^!ss47kQ1L!sC%_!u]3!s%$!}P3`Q1bn010!s#$20000!s4>1!s4~!s4~!s4~!s4bS2aO2Q1YQ2ag018IS2b!wz'!#FT$2c!y+1[!s<%dO1S2eO1S2fO2S2gO2O2f0g018fS2hQ2cg019NS2ip,!|q$2S2jQ1YQ1bQ2cO2S2kQ1W!s4$!sH+!sE'bQ2c!s=-S2lO2!#E,'000S2m!sb'!sp$ng01:oS2og01;KS2p!sf/f1O3pB0000i212HapB0121S2qQ2nQ2o!so'!t1/!sF$rQ!u<$Q!uU%sQ!t~,f!tx,gO2S2t!tj1u!t#&!tU&f!tO,!tI'v!tI1g!tI3w!tI&1G!#C0$2xO2S2y!tQ-x!vK3!sH$z!vE3{!tY1x!tY5|!tY1z!tY3}Q!x:';oS2~!wY+30!t\-~!x/9!sT-1!th232!th1~!wr3!tn&33!tn0!sn0!sF$4!vI-;O1S35O2S36!tk,35!te2!sH%7!t_38!t_035!tY59!tY17!tY3:!tY,!|'$3;O2S3<!tY-;!tY3!sH$=!tY3>!tY1;!tY5?!tY1=!tY3@!w|+=MS3A!wN,B!t\-A!w|8!sT/C!th3D!th1A!w|;E!tn1C!tn3Fg01>oS3Gg01?OS3HO1Q10Q3HO1g01@;S3IQ12!s3%YS3J!s3'A7S3Kg01A[S3L!s;'BFS3Mg01BeS3NQ3Ng01CES3Og01CeS3PQ!sQ&Q3MQ!sG$Q!sB$DIS3QQ12g01E4S3RQ12Q1bO2S3Sg01EWS3TQ3SO4g01F>S3UO7Q!sr9Q!sm$Q!s]$F^S3Vg01GES3W!s<$!s~$2cO2S3XQ14Q2eO1O3S3YO4Q3UO7O7g01Gh!t#,OO2S3Zg01HJf0f2g01I<S3[Q1ag01IVS3\O2Q1D!s6%J6f0f2O2Q3\O3dg01Jb!u>%f1O3O4S3]i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!#TD$Q1b!v&$Q2tO2f0i257__arith!sL$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%CS3^Q1`f8Q!#W/$!#Wc+Q!#W^-!#VK,:Q1jO2Q!#U[-:Q1oO2S3_Q!#Tf-:Q!#Ta$y!s90zO2Q!#S4-:Q!#S/$!#R\,:Q20O2Q!#Qo-:Q24O2Q!#Q,-:Q27O2Q!#P7-:Q29O2Q!#OR-:Q2<O2Q!#Nz-:Q2>O2Q!#N=-:Q2AO2Q!#M]-:Q2DO2Q!#Lu-:Q2HO2Q!#L@-:Q2JO2Q!#Km-:Q2LO2Q!#KB-:Q2NO2Q!#Jo-:Q2PQ!#Je%!#J5-!s>%!#J0$!#Ib-!s>%!#I]$!#I<-!s>%!#I7$!#H_-!s>%!#HZ$!#H&-!s>%!#G}$!#GR-!s>%!#GM$!#Fu-:Q2_O2Q!#FE~!#FE~!#FE~!#FE~1S3`!#:Z$3`Q!#EU&Q2jQ2mQ2qQ2rQ2sQ2uQ2vQ2wQ2yQ2{Q2|Q2}Q30Q32Q33Q34Q36Q38Q39Q3:Q3<Q3>Q3?Q3@Q3BQ3DQ3EQ3FQ3GQ!#:@-Q!#:;%Q!#:6%Q3K!#8e8!#8|@Q3T!#8l%1iO2S3a!#8_%!s^BaQ3VQ!#94,Q3ZQ3]pB212!#5k$!#5`$!#7o-i!#=y%i!vE+!sI$!#7a%!s+$!#7K%!s+$!#75%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CQ1k!|$$!#5x6!#5e,;Q!#d=$t!s90uO2S3b!#5e/;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e4;!#5e9;!#5e9;!#5e9;!#5e9;!#5e9;!#5e9;!#5e9;!#5e~!#5e~!#5e~!#5ewS3c!#5W%c!#5W~!#5W~!#5W%nO2S3d!#5WHd!#5WTn!#5W%n!#5W~!#5W&3_!{r$!#5W6!#5D,<!#D$4<Q1zO2S3e!#5D/<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D4<!#5D9<!#5D9<!#5D9<!#5D9<!#5D9<!#5D9<!#5D9<!#5D~!#5D~!#5D~!#5DiS3!#_P%3f!#56~!#56~!#56%tO2S3g!#56Hg!#56Tt!#56%t!#56~!#56'!#5#$!#566!#4{,=!#C>4=Q1}O2S3h!#4{/=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{4=!#4{9=!#4{9=!#4{9=!#4{9=!#4{9=!#4{9=!#4{9=!#4{~!#4{~!#4{~!#4{[S3!#N7%3i!#4m~!#4m~!#4m%yO2S3j!#4mHj!#4mTy!#4m%y!#4m~!#4m'e!{V$!#4m6!#4Z,>!#BT4>Q20O2S3k!#4Z/>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z4>!#4Z9>!#4Z9>!#4Z9>!#4Z9>!#4Z9>!#4Z9>!#4Z9>!#4Z~!#4Z~!#4Z~!#4ZMS3l!#4L%l!#4L~!#4L~!#4L%|O2S3m!#4LHm!#4LT|!#4L%|!#4L~!#4L'h!{H$!#4L6!#49,?!#Aj4?Q24O2S3n!#49/?!#494?!#494?!#494?!#494?!#494?!#494?!#494?!#494?!#494?!#494?!#499?!#499?!#499?!#499?!#499?!#499?!#499?!#49~!#49~!#49~!#49?S3o!#4'%o!#4'~!#4'~!#4'%~O2S3p!#4'Hp!#4'T~!#4'%~!#4'~!#4''!#l%;!#3p-@!#A$4@Q27O2S3q!#3p/@!#3p4@!#3p4@!#3p4@!#3p4@!#3p4@!#3p4@!#3p4@!#3p4@!#3p4@!#3p9@!#3p9@!#3p9@!#3p9@!#3p9@!#3p9@!#3p9@!#3p~!#3p~!#3p~!#3p1S3r!#3b%r!#3b~!#3b~!#3b$23O2S3s!#3bHs!#3bS23!vE%23!#3b~!#3b'!#xK$!#3b6!#3O,A!#@>4AQ29O2S3t!#3O/A!#3O4A!#3O4A!#3O4A!#3O4A!#3O4A!#3O4A!#3O4A!#3O4A!#3O9A!#3O9A!#3O9A!#3O9A!#3O9A!#3O9A!#3O9A!#3O~!#3O~!#3O~1S3u!#3A%u!#3A~!#3A~!#3A%6O2S3v!#3AHv!#3AT6!#3A%6!#3A~!#3A'q!zv$!#3A6!#3-,B!#?T4BQ2<O2S3w!#3-/B!#3-4B!#3-4B!#3-4B!#3-4B!#3-4B!#3-4B!#3-4B!#3-9B!#3-9B!#3-9B!#3-9B!#3-9B!#3-9B!#3-9B!#3-~!#3-~!#3-qS3!$S8%3x!~x~!~x~!~x+8O2S3y!~xIy!~xU8!~x&8!~x~!~x,!$&/$!~x7!~e-C!#>j4C!~b$S3z!~e0C!~e5C!~e5C!~e5C!~e5C!~e5C!~e5C!~e:C!~e:C!~e:C!~e:C!~e:C!~e:C!~e:C!~e~!~e~!~efS3{!~W&{!~W~!~W~!~W+;O2S3|!~WI|!~WU!$]2%2;!~W~!~W,w!zZ$!~W7!~D-D!#>$4D!~A$S3}!~D0D!~D5D!~D5D!~D5D!~D5D!~D5D!~D:D!~D:D!~D:D!~D:D!~D:D!~D:D!~D:D!~D~!~D~!~DXS3!#_A%3~!~6~!~6~!~6+=O2S40!~6H40!~6U=!~6&=!~6~!~6,z!zL$!~67!}{-E!#=>4E!}x$S41!}{0E!}{5E!}{5E!}{5E!}{5E!}{:E!}{:E!}{:E!}{:E!}{:E!}{:E!}{:E!}{~!}{~!}{JS42!zN%42!}m~!}m~!}m+@O2S43!}mI3!}mU@!}m&@!}m~!}m,}!z>$!}m7!}Z-F!#<T4F!}W$S44!}Z0F!}Z5F!}Z5F!}Z5F!}Z:F!}Z:F!}Z:F!}Z:F!}Z:F!}Z:F!}Z:F!}Z~!}Z~!}Z<S4!${k%45!}L~!}L~!}L+CO2S46!}LI6!}LUC!}L&C!}L~!}L+41!}L<!}9-G!#;j4G!}6$S47!}90G!}95G!}95G!}9:G!}9:G!}9:G!}9:G!}9:G!}9:G!}9:G!}9~!}9~!}9-S4!#Yb%48!}'~!}'~!}'+GO2S49!}'I9!}'UG!}'&G!}'~!}',4!}'<!|p-H!#;$4H!|m$S4:!|p0H!|p5H!|p:H!|p:H!|p:H!|p:H!|p:H!|p:H!|p:H!|p~!|p{S4!#Wm%4;!|b~!|b~!|b+IO2S4<!|bI<!|bUI!|b&I!|b~!|b,7!|b<!|O-I!#:>4I!|L$S4=!|O0I!|O:I!|O:I!|O:I!|O:I!|O:I!|O:I!|O:I!|O~!|OmS4>!|A&>!|A~!|A~!|A+KO2S4?!|AI?!|AUK!|A&K!|A~!|A,:!|A<!|--J!#9T4J!|',S4@!|-0J!|-:J!|-:J!|-:J!|-:J!|-:J!|-:J!|-~!|-_S4A!{x&A!{x~!{x~!{x+MO2S4B!{xIB!{xUM!{x&M!{x~!{x,=!{x<!{e-K!#8j9K!{b,S4C!{e0K!{e:K!{e:K!{e:K!{e:K!{e:K!{e~!{eQS4D!{W&D!{W~!{W~!{W+OO2S4E!{WIE!{WUO!{W&O!{W~!{W,@!{W<!{?-L!#7{9L!{<,S4F!{?0L!{?:L!{?:L!{?:L!{?:L!{?~!{?CS4!#P<%4G!{1~!{1~!{1+RO2S4H!{1IH!{1UR!{1&R!{1~!{1,C!{1<!zq-M!#7/9M!zn,S4I!zq0M!zq:M!zq:M!zq:M!zq~!zq5S4J!zc&J!zc~!zc~!zc+TO2S4K!zcIK!zcUT!zc&T!zc~!zc,F!zc<!zK-N!#6;9N!zH,S4L!zK0N!zK:N!zK:N!zK~!z=%!#C?%4M!z=~!z=~!z=+VO2S4N!z=IN!z=UV!z=&V!z=~!z=,I!z=<!y}-O!#5G9O!yz,S4O!y}0O!y}:O!y}tS4P!yo&P!yo~!yo~!yo+XO2S4Q!yoIQ!yoU!&A-%2X!yo~!yo,L!yo<!yW-P!#4S9P!yT,S4R!yW0P!yWfS4S!yI&S!yI~!yI~!yI+ZO2S4T!yIIT!yIUZ!yI&Z!yI~!yI,O!yI<!y1-Q!#3_9Q!y-$S4U!y1SS4!#6p%4V!x{~!x{~!x{+\O2S4W!x{IW!x{U\!x{&\!x{~!x{,R!x{<!xc-R!~kJS4!#5S%4X!xR~!xR~!xR+^O2S4Y!xRIY!xRU^!xR&^!xR~!xR,U!xR<!x?5S4!#4;%4Z!x1~!x1~!x1+`O2S4[!x1I[!x1U!%se%2`!x1~!x1+3^i2D!wq$12D0102010!&%,$D!s:~!s:~!s:~!s:~!s:~!s:d!~<-Sf7O1!z]%!s2%!za&S4\eQ4\g01KAf:Q1Sf8O1f7f6f3f0f2O7g01L[S4]Q1C!s%$Vg01M5S4^Q1Og01N>S4_p,2fxf8Q1FQ1<!&Kz3!&IN-!&P'-!s8+7!&I[34`!s95a!&fa&<Q4aO2dO3Q1=ef;g01OES4bO5Q!tX'0!tX4!&Oo0!t,'S4c!t0/d!t0-d!t0+S4eg01PVS4ff;Q1KQ!&eo4M!sj&2O1S4gg01Q^S4hg01R[S4iQ!s%7g01S!&S_'S4j!s1,kQ1Sf9!st$3Q4bO5O3!x6$!&ir&0Q!&iP'1SYS4l!&kv$3Q1BO1S4m!&7Q'U3S4nf0g01V@S4oQ4mQ1RQ3GQ4mO1S4p!&lg$1V`S4q!&l`-2f1O2S4rQ1Ef:!s2%sO3!&<>$i2E1rpB112EO2O2i2F1RpB012FO2Q!y;-Q!y6$!wW+9!wW&!x3$O3S4tf<Q!wy8!wK$O3S4uQ4ff<Q4gQ4hQ!v3%:!v3@!&m#$Q!se&v!vA$Q!v<%S4wQ!v7'Q4nf0Q!v,%4vQ4pO3S4xO2Q4qO3S4y!sz&!uu%;f!t@$!&?2,!um$!uh%!uf>:Q4tf=Q!zSB!zJ%!zA0z!u5&{g01W@S4|f=!&j{'Q4lg01XQS4}Q12f;O2O5!v&'4mQ!u12<!u17!wq'f0!u,8;Q4tf>!u,3!wQ%>!wQ0<!wQ4!w%%!tS2=!v^9!tH5<Q4tf?!tH11!tH&?!tH0=!xs=1Q!xe1!t_01Ef3f1O2Q1Ef>!te7!x=>>Q4tfA!tA$S4~!v9/{Q4|fA!wi/Q!wd%?!wdA@!wdB!tN&!t:,3!v'&A!v'0?!v'=4!v'B6!v''A!v'8!sq/5!sqB7f1O2S50Q1EfB!st5!vw>BQ4tfE!z/4!vt$E!vt6C!vtAD!tW%1!{]?!u'+!uK?4sQ1EfE!uB5g01Y3Q4ffG!wN0E!wN'lf9g01ZNS52!t6&D!#4H&N!~9%53O!sA%DQ1=f0!&{k,!tt$DfBQ1Ef9Q53!t~$53Q3[!#4e$Q53Q4xO2!s$$6f1!#HQT!#HE-!#H]-!#HQ~!#HQ11!&lJ:5!&Ko$!s$2S54O2S55!#I%G55Q3VQ!&Lu%!&Lj$dO1O3!#I9M54!#AZ$54Q3=!#I9~212C!tE,4!%_A%4l!tE&e!y9$_g01Zl!y},GO!{F$6fIQ4gf1f@f1f0O2O5i2G2Hx!yW$G!s+$0O7!#:=@eQ4ffH!{'0F!{'%S57!#=19z!#AV,z!#AV'Q4fQ57!#AO&!&}j%8!#AD%58!t-$j!uX$S59!#4Z+!#<~%!#7_$f0O2S5:Q1Ef;!uH$3!}q3!uD>;!#5q%IQ4gQ56O3S5;!#3Y6fQ5;Q58Q!tT8!tK%<!tK7!tI>GQ4tfJ!#4n8J!#4n5H!#4n@I!#=JU=!ut&K!x:0I!x:'<!v$:<!v$B>!v$1!#;Z7!tF$L!tF0J!tF'=!#=b3!tF%=!tF<1Ef2f0!#:2$?!tL/!wF>KQ4tfN!wF9N!wF6L!wFAM!#=+H!t7&@!ux&N!ux0L!ux'!#A~13!ux'>!ux?5!ux'B!ux/g01\:!uz;NQ4tfQ!uz9Q!uz6O!uzAP!uz=f5g01\T!tN2MQ4tfP!sw$S5?!s=+5!tQ&P!tQ6N!tQ+S5@!tT2!#?,$O!#<i7\oQ1OQ!t3-B!wI&P!wI0N!#AL,Q5@f>f1O6!t3&!#=-$51!#<q/EfPf2!t>%012Df;!#4@$Q50f2f1O1O6i2H3Hr!&bM$Hi2I2!s2&IO4O4i2J4Hfr!vD%Ji2K4Hms!s4%K!sp%n21!#_8$1012!#_A%i2L1H!sK$Li2M2R!sW%M!sW'01!sW,12!sW%N1epB212Ni2O4Hfr1!sY$Oi2P2A5!s2$P!se7!t>%!t9'Q4Hms!s`%Q!tl+!sT<R2R!sR%R!tg=!tb'S2H!#:~$Si2T2WS!s2$Ti2U2WZ!s2$Ui2V2H!tx%Vi2W2HM!s2$Wi2X3K1!ux%Xi2Y3K1!tP%Yi2Z4regs!s4$Zi2[1!&p^$[i2\2ob!s2$\i2]1m!s1$]i2^2SV!s2$^o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition eob_mem (m : word -> option byte) (ZP S op : Z) : word -> option byte :=
  if Z.land op 32 =? 0 then brk_mem m ZP S BAD (Some MSG_invalid_literal_length_code) else brk_mem m ZP S TYPE None.

Lemma blk_EOB : forall SV m ob op regs,
  KR regs -> MEMI SV m ob -> getr regs 25 = zw op -> 0 <= op < 256 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x498)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (eob_mem m ZP S op) s6p_rom)
   /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob op regs HK HM H25 Hop.
  pose proof (FINV_map_S _ m (MEMI_FINV SV m ob HM)) as WS.
  pose proof HK as HK'. destruct HK as (K2 & K10 & K12 & _).
  pose proof Hd_ZS as HdZS. clear_layout. unfold eob_mem.
  destruct (Z.eqb_spec (Z.land op 32) 0) as [H32|H32].
  - symex DPImg.psegs fastC6p 10%nat [false] NoReads [(25, EVar 32%nat)] [(32%nat, 256)] NoRegions [op] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x498)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    symex_reg HR (5%bv : reg) as A5.
    destruct (brk_msg SV m ob MSG_invalid_literal_length_code R ltac:(rewrite (Hfr 10%bv eq_refl); exact K10)
                ltac:(rewrite (Hfr 12%bv eq_refl); exact K12) HM ltac:(rewrite A5; reflexivity)) as (R2 & Hms2 & Hfr2).
    exists R2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
    intros r0 Hr0. rewrite (Hfr2 r0 Hr0). exact (Hfr r0 Hr0).
  - symex DPImg.psegs fastC6p 10%nat [true] NoReads [(25, EVar 32%nat)] [(32%nat, 256)] NoRegions [op] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x498)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    symex_reg HR (5%bv : reg) as A5.
    destruct (blk_MODE m TYPE R ltac:(rewrite (Hfr 12%bv eq_refl); exact K12) A5 ltac:(unfold TYPE; lia) WS) as (R2 & Hms2 & Hfr2).
    exists R2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
    intros r0 Hr0. rewrite (Hfr2 r0). exact (Hfr r0 Hr0).
Qed.

End Walk.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
