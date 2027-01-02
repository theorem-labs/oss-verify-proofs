(*         (ZIB_P P-IFW): J6P/If6_4p's inner sections over IfwCtxp.iff_pre_w (the state's strm and next fields free) at any fixed tables LFX / DFX: J6B/Ifw4's construction (          's           +              ) on P (            ).  Top-level definitions stay J6P's. *)
(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_4 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p If6_2p If6_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import If6_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfwLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6BP Require Import IfwCtxp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import Ifw1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import Ifw2p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import Ifw3p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Ifw4p () := KReplay.lz_vm "#$9hI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t_G1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6P6If6_1p7KREGS6pC9!srU3J6S:InffastCtx6ffx_of!tdW8ZlibSpec6zmodel<InflateState:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addr!u}{code!u}|code!{M25Logic2eq00C8!tEVPropExec4getrK!~+D1!~+>Z!}_/!tk-4True01C!t'@4BvWf!xQW2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC=add!x{g;!x{&Fast6x_last!s}s5x_end!s|vbeg!s|s7x_wsize!s~whav!s~xnext!y><4lxor!{ce5zaluwK!#:f?5Instr5aluop03!{[@3!u~g6ZIface6wrap32!|8=sub!#509x00I!#50U6CatSim6msteps00!#<|[2DP5DPImg5psegs!#6d`mk!}qY!#>V$D6P6Segs6p7s6p_rom!#?Jd4p6dwp_pc!wb<8eqb_spec!#:vs8is!|$%!#CB;7reflect!#7b=3eqb!sf<4bool!sc?ltb!{k,5Lists7ListDef6Forall02I!}PY6!}P%8sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!vQ;3appK!vn<list!#=~3!sF31!tpd6NoVals!snd2F0!vLeF0'K!xqj1K!zhA1!#7dF;branch_!sx&!#9-c4expr!xC>3nat!sEC!tUl1!#D3eed!~2C1!}Aa9scs!}Bj=!t`%_of_revK!#F;;1I!#H&<!{Je7pins_ok!#6G<prod00I!xTj0K!t7A!#H?<2le!sB<>pow_pos_nonneg!sN<:pow!sJ'!#:rr7is_bitsI4!tK&9micromega:ZM!s1';!t`%!t?$!#W?-!#6M70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!#5u$!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#<#=!v>$!uvG3!sj<!#^#&2!t~I3!x:<8B!t;&C!{'@CZ!sT$Checker_sound!#4o72eq01!srA=!sr0C!{9<4find!w/E7!#9<evv!#6Uc8vb_goalsI!#<'?!#7fd8f!t7&!sperg!u%&!#;h_6region!uQf;symex!yt%!#L]d1p7fastC!#e%X!#;z0NoReads!#DJ`9sym_state01!w9bsentry!#=;[!t_5!#Kwa3run!xme!uK$!t_%!#Kz;6length!#lO=N00!#b_@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~Re6reg_i!wre7changed!soesr_pins!v=a5sr_id!#N0A2!wIbinv!x6d4s_pc!sia9mem!#KX_!vR+_logC!#=\68eq_ind_r!#=z9x01!s^83no!#d%<8lt!#\K$!#;h;8BoolSpec00!#R{S6!#]IxsizeK!#@]?!#IV/!#BnD5Psatz06!sOK2!tLN1!#J\?3!sD@!#GCE!#gLn7arr_len!w|t9is_window!#WMj3!sok;!sok4!#ASf=!$#V$P_frame!~e<tra!#7Cb6sr_ge!~w=6moduloC3!#<y$7tactics<f_equal_help!sc<7div_mod!#fv<mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!|Q$8PreOmega1Z;div_0_r_!#r~-!sL5mod!sL'!~YN3!#3VJ4!~F>3P!#bv$!spI5!sOK7!#RIE7!#R#H!#4TE4!sIE5!#_G75Fals!#_Hf:!#BB$_sub!~Pk9!sok<!#Sv59SatDivModCZ_!{3$onneg!#_AB9mod_smallC!tkd6szwrap!#3n]Aux>!sk%32!td%".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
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
Lemma blk_DX : forall SV m ob didx hold bits fin regs,
  KR regs -> MEMI SV m ob -> 0 <= didx < DCN ->
  let here := code_at s (is_distcode s) didx in
  let op := code_op here in let e := op mod 2 ^ 4 in
  getr regs 7 = zw (DC + 4 * didx) -> getr regs 27 = zw op -> getr regs 11 = zw hold -> getr regs 17 = zw bits ->
  getr regs 13 = zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (bits < e -> fin + 1 <= IN) -> (bits + 8 < e -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := dpull (ic_input c) fin hold bits e in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x25c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x2b4)) : word) m s6p_rom)
   /\ KR R /\ getr R 1 = zw e /\ getr R 25 = zw bits' /\ getr R 11 = zw (hold' / 2 ^ e)
   /\ getr R 27 = zw (hold' mod 2 ^ e + code_val here) /\ getr R 13 = zw (I0 + fin')
   /\ (forall r, reg_in r [1; 11; 13; 17; 25; 27]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ e <= bits' < 64 /\ 0 <= fin' <= IN
   /\ 0 <= hold' / 2 ^ e < 2 ^ (bits' - e) /\ 0 <= hold' mod 2 ^ e + code_val here < 2 ^ 17.
Proof.
  intros SV m ob didx hold bits fin regs HK HM Hdidx here op e H7 H27 H11 H17 H13 Hbits Hhold Hfin Hin1 Hin2. subst e.
  pose proof (distcode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (ctab_read_val DPImg.psegs m DC DCN (code_at s (is_distcode s)) didx (DC + 4 * didx + 2) Htab Hdidx ltac:(lia)) as RDval.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval. change (code_op here) with op in Hop.
  pose proof (MEMI_in C SV m ob HM) as Hin_m. pose proof Hinp_b as Hinb.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  set (e := op mod 2 ^ 4) in *.
  assert (He : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear Htab HM. unfold dpull.
  destruct (Z.ltb_spec bits e) as [Hbe|Hbe].
  - specialize (Hin1 Hbe). destruct (Hinb fin ltac:(lia)) as [Hv0 Hv1].
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
    assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    pose proof (pull1_lt hold bits (arr_get (ic_input c) fin) Hhold ltac:(lia) ltac:(lia)) as Hh1.
    destruct (Z.ltb_spec (bits + 8) e) as [Hbe8|Hbe8].
    + (* [comment removed for export] *)
      specialize (Hin2 Hbe8). destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
      assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8)).
      { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
      pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)) as Hh2.
      pose proof (Z.pow_le_mono_r 2 (bits + 16) 63 ltac:(lia) ltac:(lia)) as Hh2'. change (2 ^ 63) with 9223372036854775808 in Hh2'.
      pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)) as Hpb0. pose proof (Z.pow_pos_nonneg 2 (bits + 8) ltac:(lia) ltac:(lia)) as Hpb8.
      set (hold' := hold + arr_get (ic_input c) fin * 2 ^ bits + arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8)) in *.
      assert (Hh'0 : 0 <= hold') by (subst hold'; nia).
      symex DPImg.psegs fastC6p 30%nat [false; false] [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (27, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat);
         (13, EAdd (EVar 37%nat) (EVar 38%nat)); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63);
         (39%nat, 256); (40%nat, 256); (41%nat, 65536)] NoRegions
        [DC; didx; op; hold; bits; I0; fin; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1); code_val here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x25c)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [subst e; brc | idtac "LEFT_DX2" G] end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (27%bv : reg) as A27. symex_reg HR (13%bv : reg) as A13.
      all: idtac "DX2_MAIN".
      split; [rewrite A1; subst e; reflexivity|].
      split; [rewrite A25; f_equal; brc|].
      split. { rewrite A11, ?Z1, ?Z0. subst e. rewrite zalu_srl_small by lia. f_equal. f_equal. subst hold'. lia. }
      split. { rewrite A27, ?Z1, ?Z0. subst e. rewrite (Z.land_comm _ (Z.lxor _ _)), negmask_land by lia. f_equal.
               match goal with |- ?a mod _ + _ = _ => replace a with hold' by (subst hold'; lia) end. reflexivity. }
      split; [rewrite A13; f_equal; lia|].
      split; [fr_weak Hfr|].
      pose proof (Z.mod_pos_bound hold' (2 ^ e) Hpe0) as Hme.
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]. lia.
    + (* [comment removed for export] *)
      set (hold' := hold + arr_get (ic_input c) fin * 2 ^ bits) in *.
      pose proof (Z.pow_le_mono_r 2 (bits + 8) 63 ltac:(lia) ltac:(lia)) as Hh1'. change (2 ^ 63) with 9223372036854775808 in Hh1'.
      pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)) as Hpb0.
      assert (Hh'0 : 0 <= hold') by (subst hold'; nia).
      symex DPImg.psegs fastC6p 30%nat [false; true] [RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (27, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat);
         (13, EAdd (EVar 37%nat) (EVar 38%nat)); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63);
         (39%nat, 256); (40%nat, 65536)] NoRegions
        [DC; didx; op; hold; bits; I0; fin; arr_get (ic_input c) fin; code_val here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x25c)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [subst e; brc | idtac "LEFT_DX1" G] end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (27%bv : reg) as A27. symex_reg HR (13%bv : reg) as A13.
      all: idtac "DX1_MAIN".
      split; [rewrite A1; subst e; reflexivity|].
      split; [rewrite A25; f_equal; brc|].
      split. { rewrite A11, ?Z0. subst e. rewrite zalu_srl_small by lia. f_equal. f_equal. subst hold'. lia. }
      split. { rewrite A27, ?Z0. subst e. rewrite (Z.land_comm _ (Z.lxor _ _)), negmask_land by lia. f_equal.
               match goal with |- ?a mod _ + _ = _ => replace a with hold' by (subst hold'; lia) end. reflexivity. }
      split; [rewrite A13; f_equal; lia|].
      split; [fr_weak Hfr|].
      pose proof (Z.mod_pos_bound hold' (2 ^ e) Hpe0) as Hme.
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]. lia.
  - (* [comment removed for export] *)
    symex DPImg.psegs fastC6p 30%nat [true] [RVal (EVar 39%nat)]
      [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (27, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat);
       (13, EAdd (EVar 37%nat) (EVar 38%nat)); (5, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63);
       (39%nat, 65536)] NoRegions
      [DC; didx; op; hold; bits; I0; fin; code_val here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x25c)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [subst e; brc | idtac "LEFT_DX0" G] end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (1%bv : reg) as A1. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11.
    symex_reg HR (27%bv : reg) as A27.
    all: idtac "DX0_MAIN".
    split; [rewrite A1; subst e; reflexivity|].
    split; [rewrite A25; f_equal; brc|].
    split. { rewrite A11. subst e. rewrite zalu_srl_small by lia. reflexivity. }
    split. { rewrite A27. subst e. rewrite (Z.land_comm _ (Z.lxor _ _)), negmask_land by lia. reflexivity. }
    split; [rewrite (Hfr 13%bv eq_refl); exact H13|].
    split; [fr_weak Hfr|].
    pose proof (Z.mod_pos_bound hold (2 ^ e) Hpe0) as Hme.
    split; [lia|]. split; [lia|]. split; [lia|].
    split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DOP : forall m e bits' dist fout regs,
  KR regs -> getr regs 1 = zw e -> getr regs 25 = zw bits' -> getr regs 27 = zw dist -> getr regs 14 = zw (P0 + fout) ->
  0 <= e <= bits' -> bits' < 64 -> 0 <= dist < 2 ^ 17 -> x_beg X <= fout <= ON ->
  let opd := fout - x_beg X in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2b4)) : word) m s6p_rom)
              (mkst R (if dist <=? opd then ((waddr! (AddrP.f_inflate_fast + 0x340)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x2c0)) : word)) m s6p_rom)
   /\ KR R /\ getr R 17 = zw (bits' - e)
   /\ (forall r, reg_in r [7; 17]%bv = false -> getr R r = getr regs r)
   /\ 0 <= opd <= ON.
Proof.
  intros m e bits' dist fout regs HK H1 H25 H27 H14 He Hb Hdist Hfout opd.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout.
  destruct (Z.leb_spec dist opd) as [Hd|Hd].
  - symex DPImg.psegs fastC6p 10%nat [true] NoReads
      [(1, EVar 32%nat); (25, EVar 33%nat); (27, EVar 34%nat); (14, EAdd (EVar 35%nat) (EVar 36%nat)); (20, EAdd (EVar 35%nat) (EVar 37%nat))]
      [(32%nat, 64); (33%nat, 64); (34%nat, 2^17); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^32)] NoRegions
      [e; bits'; dist; P0; fout; x_beg X] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2b4)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G =>
           first [ replace (P0 + fout - (P0 + x_beg X)) with opd by lia; apply (proj2 (geu_szwrap32 opd dist ltac:(lia) ltac:(lia))); lia
                 | idtac "LEFT_DOPa" G] end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A17; f_equal; brc|]. split; [fr_weak Hfr|]. subst opd; lia.
  - symex DPImg.psegs fastC6p 10%nat [false] NoReads
      [(1, EVar 32%nat); (25, EVar 33%nat); (27, EVar 34%nat); (14, EAdd (EVar 35%nat) (EVar 36%nat)); (20, EAdd (EVar 35%nat) (EVar 37%nat))]
      [(32%nat, 64); (33%nat, 64); (34%nat, 2^17); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^32)] NoRegions
      [e; bits'; dist; P0; fout; x_beg X] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2b4)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G =>
           first [ replace (P0 + fout - (P0 + x_beg X)) with opd by lia;
                   pose proof (proj1 (geu_szwrap32 opd dist ltac:(lia) ltac:(lia))); lia
                 | idtac "LEFT_DOPb" G] end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A17; f_equal; brc|]. split; [fr_weak Hfr|]. subst opd; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DW : forall SV m ob dist fout regs,
  KR regs -> MEMI SV m ob -> getr regs 27 = zw dist -> getr regs 14 = zw (P0 + fout) ->
  0 <= dist < 2 ^ 17 -> x_beg X <= fout <= ON -> fout - x_beg X < dist ->
  let opw := dist - (fout - x_beg X) in
  let err := (x_whave X <? opw) && negb (x_sane X =? 0) in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2c0)) : word) m s6p_rom)
              (mkst R (if err then ((waddr! (AddrP.f_inflate_fast + 0x550)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x2d4)) : word)) m s6p_rom)
   /\ KR R /\ getr R 7 = zw opw
   /\ (forall r, reg_in r [7; 25]%bv = false -> getr R r = getr regs r)
   /\ 0 < opw <= dist /\ (err = false -> opw <= x_whave X \/ x_sane X = 0).
Proof.
  intros SV m ob dist fout regs HK HM H27 H14 Hdist Hf1 Hf2 opw err.
  pose proof (islw_sane _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6BP.IfwCtxp.MEMI_scalars C SV m ob HM)) as Fsane.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear HM. subst err. cbn [x_whave x_sane ffx_of] in *.
  destruct (Z.ltb_spec (is_whave s) opw) as [Hw|Hw]; cbn [andb].
  - destruct (Z.eqb_spec (is_sane s) 0) as [Hz|Hz]; cbn [negb].
    + symex DPImg.psegs fastC6p 10%nat [false; false] [RVal (EVar 37%nat)]
        [(27, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat)); (20, EAdd (EVar 33%nat) (EVar 35%nat)); (30, EVar 36%nat); (19, EAdd (EVar 38%nat) (ELit 7160))]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [dist; P0; fout; x_beg X; is_whave s; is_sane s; S] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2c0)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [assumption | subst opw; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia | idtac "LEFT_DWa" G] end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (7%bv : reg) as A7.
      split; [rewrite A7; f_equal; subst opw; brc|]. split; [fr_weak Hfr|]. split; [subst opw; lia|]. intros _; right; exact Hz.
    + symex DPImg.psegs fastC6p 10%nat [false; true] [RVal (EVar 37%nat)]
        [(27, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat)); (20, EAdd (EVar 33%nat) (EVar 35%nat)); (30, EVar 36%nat); (19, EAdd (EVar 38%nat) (ELit 7160))]
        [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
        [dist; P0; fout; x_beg X; is_whave s; is_sane s; S] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2c0)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [assumption | subst opw; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia | idtac "LEFT_DWb" G] end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (7%bv : reg) as A7.
      split; [rewrite A7; f_equal; subst opw; brc|]. split; [fr_weak Hfr|]. split; [subst opw; lia|]. intros E; discriminate E.
  - symex DPImg.psegs fastC6p 10%nat [true] NoReads
      [(27, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat)); (20, EAdd (EVar 33%nat) (EVar 35%nat)); (30, EVar 36%nat); (19, EAdd (EVar 38%nat) (ELit 7160))]
      [(32%nat, 2^17); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^63)] NoRegions
      [dist; P0; fout; x_beg X; is_whave s; is_sane s; S] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2c0)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [assumption | subst opw; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia | idtac "LEFT_DWc" G] end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7.
    split; [rewrite A7; f_equal; subst opw; brc|]. split; [fr_weak Hfr|]. split; [subst opw; lia|]. intros _; left; exact Hw.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DWP : forall m opw regs,
  KR regs -> getr regs 7 = zw opw -> 0 < opw < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2d4)) : word) m s6p_rom) (mkst R (dwp_pc (x_wnext X) opw) m s6p_rom)
   /\ (forall r, getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Ifw4p ()) [] "#'4\p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;g003;Q!t<$3gS1<!t3$!t'&=O1S1>Q1:O2S1?g004Lp,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1@g006bS1Ap,1sO1g008>S1B!s4+9[S1Cp,3LFXp,3DFXp,1Sg00:i!sI%O4S1DQ!sI8<E!sI,Ef0O<g00=bS1FQ!up$><S1Gf1g00?>S1HQ1>g00?aS1IQ1<!s%$!u^&JO1S1Kg00@?S1Lg00@[S1MQ1>Q1KO2dO3O2g00A>S1Nf2O1O3g00BCS1Og00B^S1Pg00C:S1Qf3O2Q1Pf3g00CXS1RQ1I!vo/SQ!tJ&!wx$TO1S1UO2S1VO2O2Q1OQ!u1$Q1Gf3Q!u#$Q1SQ1LO3S1WO2Q1N!wE$O1O3!sS9!t;%!w}$XO1!s`&Y!s`'ZP!s`C2!v4/ZO1S1[!sm+\!sm&1S!sl@<Q!vm%]!s_+^!s_$g00D5S1_!yI$g00DRQ1@O1O2O1S1`!sw>6!so+a!so$Q!sj$P0g00Ei!sj-b!uQAXO1!so+c!so3G?!so-d!uTA2!uW&e!sw-f!uY'HU!so%1S1g!t^A]!se-h!se'Im!se+i!tTA]O1S1jO1S1k!sk&l!sk'KE!sk$S1mO1S1n!sn>5!tP+o!y:'WB!xLC4O1S1p!s`+q!vj&DO1S1r!ujAp!uj-s!s^&EO1S1t!s^A<!{:&u!sf-v!ue'L]S1wg00M;S1xg00NCS1yg00NoS1z!{3$Q!#4&&O3Q!s9&!xX%{!u`A!t=/|!t}&wQ1xQ1y!sn'Q!#4w&!t%3}!t%ApO1S1~!t+'20!zO,!#3&%2!}F-!s%5Z!#7p$!s$42O1S2!~BB[!uL,22!tF'!{r%WBg00OMg00P_Q1m!sX$!uH&O2!s4/S23!t3>=!t-+4!t-&!v8&1S25!s^>Z!s^+6!s^&IQ!|u%S27O3!uH<!}@-28!s`&SO1S29O3O2!s$Cg00Q<S2:Q1?!s%$Og00QVS2;g00RZS2<g00SbS2=p,2fxf5!tJ$9!wk-<!~u'!wt5!s;%~O1S2>!wq1S2?!s51@!u7&Af7g00TdS2BO5Q!tD'0g00V0S2CQ1mf6O2f7Q2BO!vk$0Q1>O1S2D!v>,1f0O2S2EQ1Gf6f0O2O3i201rpB1120O2i211RpB0121O2f2!s_,5Q!#9^?6Q!#9C?6Q!#8s>6Q!#8X$`!s>5aO2Q!#7f36Q!#7N$d!s>5fO2Q!#6^36Q!#6F$i!s>5lO2Q!#5_36Q!#5L?6Q!#51$r!s>5sO2Q!#4a36Q!#4A${!s>5|O2Q!~o46Q!~T$!}d46Q!}L$!|o46Q!|\$!|O46Q!|<$!|/16Q!{o$!{gI!su07!xQA7!xQ@7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQA7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ77!xQMQ!#53,Q2;Q2<!#3^'9Q2Af;Q!#3r0Q!#3m$:O2!sA&O3Q!#3e'!#3\$:!#3\$!#3W&!#3R'0!to,9!y`A:!y`@:!y`::!y`::!y`::!y`::!y`::!y`::!y`A:!y`::!y`::!y`::!y`::!y`::!y`::!y`::!y`7:!y`N!ss/;!x0@;!x0:;!x0:;!x0:;!x0:;!x0:;!x0:;!x0A;!x0:;!x0:;!x0:;!x0:;!x0:;!x0:;!x0:;!x07;!x0K!~h>=Q2Af?!~h9>O2!sA&!~h5>!~hE=!y?@>!y?:>!y?:>!y?:>!y?:>!y?:>!y?:>!y?A>!y?:>!y?:>!y?:>!y?:>!y?:>!y?:>!y?:>!y?7>!y?L!sq/?!wh:?!wh:?!wh:?!wh:?!wh:?!wh:?!whA?!wh:?!wh:?!wh:?!wh:?!wh:?!wh:?!wh:?!wh7?!whI!~#>AQ2AfC!~#9BO2!sA&!~#5B!~#EA!xw:B!xw:B!xw:B!xw:B!xw:B!xw:B!xwAB!xw:B!xw:B!xw:B!xw:B!xw:B!xw:B!xw:B!xw7B!xwJ!so/C!wN:C!wN:C!wN:C!wN:C!wN:C!wNAC!wN:C!wN:C!wN:C!wN:C!wN:C!wN:C!wN:C!wN7C!wNG!}E>EQ2AfG!}E9FO2!sA&!}E5F!}EEE!x]:F!x]:F!x]:F!x]:F!x]:F!x]AF!x]:F!x]:F!x]:F!x]:F!x]:F!x]:F!x]:F!x]7F!x]H!sm/G!w4:G!w4:G!w4:G!w4:G!w4AG!w4:G!w4:G!w4:G!w4:G!w4:G!w4:G!w4:G!w47G!w4E!|i>IQ2AfK!|i9JO2!sA&!|i5J!|iEI!xC:J!xC:J!xC:J!xC:J!xCAJ!xC:J!xC:J!xC:J!xC:J!xC:J!xC:J!xC:J!xC7J!xCF!sk/K!vr:K!vr:K!vr:K!vrAK!vr:K!vr:K!vr:K!vr:K!vr:K!vr:K!vr:K!vr7K!vrC!|5>MQ2AfO!|59NO2!sA&!|55N!|5EM!x%:N!x%:N!x%:N!x%AN!x%:N!x%:N!x%:N!x%:N!x%:N!x%:N!x%:N!x%7N!x%D!si/O!vX:O!vX:O!vXAO!vX:O!vX:O!vX:O!vX:O!vX:O!vX:O!vX:O!vX7O!vXA!{Y>QQ2AfS!{Y9RO2!sA&!{Y5R!{YEQ!wg:R!wg:R!wgAR!wg:R!wg:R!wg:R!wg:R!wg:R!wg:R!wg:R!wg7R!wgB!sg/S!v>:S!v>AS!v>:S!v>:S!v>:S!v>:S!v>:S!v>:S!v>:S!v>7S!v>?!z}>UQ2AfW!z}9VO2!sA&!z}5V!z}EU!wM:V!wMAV!wM:V!wM:V!wM:V!wM:V!wM:V!wM:V!wM:V!wM7V!wM@!se/W!u|AW!u|:W!u|:W!u|:W!u|:W!u|:W!u|:W!u|:W!u|7W!u|=!zI>YQ2Af[!zI9ZO2!sA&!zI5Z!zIEY!w3AZ!w3:Z!w3:Z!w3:Z!w3:Z!w3:Z!w3:Z!w3:Z!w37Z!w3>!sc/[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[7[!u[;!yf>]Q2Af_!yf9^O2!sA&!yf5^!yfE]!vj:^!vj:^!vj:^!vj:^!vj:^!vj:^!vj:^!vj7^!vj<!sa/_!uA:_!uA:_!uA:_!uA:_!uA:_!uA:_!uA7_!uA9!y'>aQ2Afc!y'9bO2!sA&!y'5b!y'Ea!vP:b!vP:b!vP:b!vP:b!vP:b!vP:b!vP7b!vP:!s_/c!u#:c!u#:c!u#:c!u#:c!u#:c!u#7c!u#7!xO>eQ2Afg!xO9fO2!sA&!xO5f!xOEe!v6:f!v6:f!v6:f!v6:f!v6:f!v67f!v68!s]/g!te:g!te:g!te:g!te:g!te7g!te5!ws>iQ2Afk!ws9jO2!sA&!ws5j!wsEi!ut:j!ut:j!ut:j!ut:j!ut7j!ut6!s[/k!tK:k!tK:k!tK:k!tK7k!tK3!w?>mQ2Afo!w?9nO2!sA&!w?5n!w?Em!uZ:n!uZ:n!uZ:n!uZ7n!uZ4!sY/o!t1:o!t1:o!t17o!t11!vc>qQ2Afs!vc9rO2!sA&!vc5r!vcEq!u@:r!u@:r!u@7r!u@2!sW/s!so:s!so7s!so/!v/>uQ2Afw!v/9vO2!sA&!v/5v!v/Eu!t~:v!t~7v!t~0!sU/w!sU7w!sU,!uS>yQ2Af{!uS9zO2!sA&!uS5z!uSEy!td7z!td,g00W;g00W]S2F!$Ts$Q1QO2g00Y7S2G!s[$;Q!sB/3S2Hg00YZS2I!s?02S2JO2Q2Jg00Z7S2KQ2GQ2H!uo=p+01AQ2Ap+01!$'r4KQ1:f2!$Pw9!$Pz-!$U|,!$Po-S2L!$P|0O1S2M!$Po%N!t-%g00ZWS2O!u>+p+01BO2S2P!tG7!t2%!$Qj1Q!sy&R!sX4!$Ru-<Q!t]7!$c^%2Tn010!s#$20000!s401!v=,!xq4!t}$!xt:1Q!wn$[4S2Ug00[US2Vg00\^S2WQ2<!sa$g00]eS2Xp+01@g00^jS2YQ1;g00_GS2ZQ1;!wk&Z!xu/g00_gS2[Q1;O1O3S2\!y`$`GS2]!s0$aOS2^g00bSS2_O4S2`O3S2ag00cXS2bg00daS2cg00eAS2dg00f3S2eg00g<S2fQ!s%~fQ2fg00g[S2g!wK%hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39g00h:S3:Q1QO1O4S3;Q2[Q2VO1!~I&;g00iCS3<Q2`Q39O2Q!s1&!sY&2O3eQ!xd,!sA$;O4eg00jHS3=Q2VQ2aO2O6g00jiS3>!sQ/2ZQ2VQ!tC,O3S3?O4S3@eQ3@g00l1S3A!sj$!t1'CQ!yj%AQ!ye$Q!y`+BQ2\O3Q2]O3Q2^Q!y3$3BO3Q3?f0O4Q!tH+CQ3BQ!t5%CeQ3Cg00m@S3!{d'!{a&!$^A&K!|V%3EO2S3FQ1N!si$!#Z+2!sY&lO2S3GQ1N!{6+O1S3HO3S3Ig00m[S3JO2!{y$Q3DQ3IQ3Jf[Q1LO4O4!sv,!t6$!w/$X!uP&!ua1C!ua7KQ2eQ!xJ%LO2!to1!tb%3<Q3K!x3$!sD$3JO2O2S3MeQ3Meg00n7S3NQ3K!tB&Zg00o@S3O!xt%o`S3PO2S3Qg010iS3RQ1;Q3PQ1KQ3LO4Q2ZQ3QQ!s=,kQ39O4Q2[Q3QO1O3O3S3SO3S3TeQ3TQ3DQ1Og011IS3UQ1Qp+01DO2S3VQ1P!s3$Q1VO2S3W!#;U%OQ!sN$!vy,2S3XQ1P!#8x,RQ1SQ1kO2S3YO2S3ZO2S3[!u`$S3\!w9$VQ3Wg011eS3]Q!$s7+j!wq%^O2S3_Q1PQ1QQ1SO2S3`!tE&3^O2!s?'!t6$!sS%aO2!$x?$!s+%S3b!sV&!sd%cQ3Jg012MS3d!s[%f1O3pB0000i222HapB0122S3eQ!sS$!t<'!s~/!sF$fQ!u#,!xT$gO2S3hQ!to,g!to3!sH$i!to3j!t7'!t_%g!t_,!tY'k!tY1i!tY3l!tY'UO2S3m!tQ,1U!tQ,V!tF3n!tF01U!tF5o!tF0!sh0!sF$p!uy-8O1S3qO2S3r!uy-q!uy3!sH$s!tY3t!uy1q!tY5u!uy1s!tY3v!tY'!z'$w!uy-k!tQ+3Y!tF3x!uy1k!tF5y!tF1Y!tF3z!tF'B!{k,{!tL-!s=+!u}0!sT/|!tc3}!tc1!sQ&!ti5~!ti1|!ti240!ti'!$rl&2S41!ti-A!ti9!sT-2!ti243!ti1A!ti:44!ti0!sn0!sF$5!ti%g0131S46!t@,7!tn,!s=,!tn0!sT/8!tn39!tn0!sQ'!tn5:!tn18!tn3;p-0Q1;Q2[g014JS4<O1g0156S4=Q!s3'VQ1;f!tV$>g0164S4?Q1;!sB$6RS4@g0176S4A!s;'7aS4Bg018@S4CQ4Cg018`S4Dg019@S4EQ!sQ&Q4BQ!sG$Q!sB%dS4F!sB::HS4GQ1;g01;3S4HQ1;!#Hm$4Ig01;VS4Jg01<=!s>$3O2S4KO4g01<`S4LO7g01=@!t%7f3O6S4M!sH%dS4NQ4CO1Q!tV9Q!tQ$Q!tA$>FQ4KO4Q4LO7O8g01>m!sY,DO2S4Og01?Of0f2g01@AS4PQ2KQ2cO2S4QQ1FQ2Kg01@[f0f2O2Q2cO3dg01A!t2$1Qf1O3O4S4Ri234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!xp$6i274__p!s4%7S4S!x^&1O!z&%f0O2f1O2!y7%f1!y606!s+$7S4Tf0!#;a%U!#5s$+01Up+01QO3i287__arith!tO$8i297__sat65!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%70!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%8!tx%HQ3_Q3bQ3eQ3fQ3hQ3jQ3kQ3lQ3mQ3nQ3oQ3pQ3rQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3}Q3~Q40Q41Q43Q44Q45Q47Q49Q4:Q!}x-!}f$Q!}n&Q4>Q!}]&Q4!{a8Q!}?9Q4M!{eBKQ!|{$Af!s4$!}A%SO2Q11Q1TO!zu$!{}$S4UO7Q!|a+UO8Q4OQ4R!v5$!wZ%!wO%5!zj%!zb'V!zb+f1Q1Pf0Q!%5]&Pf1!#=32!zb+W!zb$!#CU%U!zb1!t4$!ww%!wl%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$HO4Q3DQ3[Q3J!s/$XQ3Zp,7Hwnext0!s0+1O4Q1LO4S4X!#HI%!#E6%g01BIS4Y!#HK%C!#HK2D!#HK54ZQ37O2S4[!#94$4[Q!%9&,!#F7&4YQ4ZQ38O2S4\!sO&\Q3Y!sO$!#H\%4]eQ4]eg01CNS4^Q4ZQ2ZQ3Og01DXS4_Q1;O2S4`Q3RQ!s4$Q37Q1V!#HM$!s=08Q3Y!#HM$4`O1S4aO3O3S4bO2S4ceQ4cQ1LQ3JeQ3JeS4dg01E7S4e!um&D!um3E!um7fQ4aO2S4geQ4gQ1Lg01FAS4h!#N$%G!ss&E!ss3F!ss7iQ2[!u`%GKS4jQ2KO2O1S4kO4S4leQ4lg01HRS4mp,2fxQ2<g01I_S4nQ2pQ2Z!#7~$Q2[Q2KO1O3S4og01JkS4pQ3SQ4bQ4k!tK&!tV'G!tV$S4qQ2]!tW%Q2@!#Yc%2@Q1LQ1M!s2%O2dO3S4rp+01HQ2Bg01L4S4sQ3:Q2MO1S4t!wo$PQ2eQ2gO1!s4-f!s7$!s90h!s40i!s40j!s40k!s40l!s4+3L!s=-n!sK0o!s40p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4/30!s40!vw032!s403!s404!s405!s4+39!z8$P!#Q[$!s$_S4u!#CJ$M>S4!vC$fQ38O1S4wQ!}V37!#`]0!s%;8!#`i2!#`o%4xO1!~T8!s|H!s%'!sl$!s$<S4y!t372g!t3Q!s%\!tM$!s$dS4z!u:6!}K%Q!sB8h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!yU932!s=93!s=94!s=95!s=96!s=%!#=d$!s$cS4{Q2[Q4jO1!#<j$Q4jQ4j!#<e$|!sA2!s%&PQ1;O2Q4_O2Q3P!sQ%}O9S4~Q3?Q4P!#=X$NES50Q4=!#fT$2S51Q3RQ!s9,Q!sU$O4S52O2Q1FQ51g01OOS53Q2<Q!#=i%cQ4oQ4pg01PQS54Q2@!#=_$g01Q^S55Q1;Q4qO2Q4kO5!#gj'8Q52O3dQ4Qg01R>S56Q10f0O1Q10f1O1!#dE&0f2O1f1f0!#to%;g01R\S57f3f2O2Q!s/$1O2O3S58!#Fj$!#tb%57f!#Nm$!s/$0O2!sh&0f3O1!sA$3!#Ux%59Q58!sB&4O1!t$$!sB&g01SFf2!tO%f0n20!#qQ&12!s-%0i2I2b!#q,$Ii2J2b!#PO$Ji2K1n!s1$KS5:Q!uW459pB112I!s+$J!s+$KS5;f0Q19Q2AQ1NQ2@O1S5<Q4P!{^$@!wL%!uR$!sK%!uT$Q19Q5<O2O3dO4i2L1HpB212LS5=f4f3!u4&L!#w--g01SjS5>!#D%%G!#D%2H!#D%55?g01U0S5@Q4~O1S5A!w[%O!#tB%2Kg01V5S5Bf0g01W=S5Cg01XFQ3Sg01YOO2S5DQ5AO2O2g01ZSS5EO3S5F!#kg'!ww%S5G!#ks%I!xH%!#L1,0!u3%[3S5H!#F>%IQ5?Q4~O4!#yS4GQ!#D:$I!#yS2!#k-$!uH$\8S5I!uH&JO2O1g01];S5KQ5?!sb$g01^CS5L!sJ&MO3!#w2%!$+U$!#vn&!#{,/!vx+H!vx3I!vx7NQ!vk0!v0+!v#+J!v#8Q!uz+JQ5N!uz:H!#|O%J!uz:NQ!um%Q5KQ5N!ss&!u[9!#}`@I!t7&!$nJ4N!s=,O!#z`6!$nI=!vl1J!vl3K!#J9$5O!vo2P!voCL!voBLQ5P!vo:J!u^&L!vo:P!vo/P!ss&!vo3!uM0K!uM3L!y;7QQ5Af1!uJ51G!#5X$S5R!uS&M!s5%S!uV>MQ5Q!uV:K!uV&M!uV11!uV'Q!uV/Q!ss&!uV1!y?AM!t/&!$k9$S5T!yB4O!yB=!$kV/S5U!yE0!vp+M!vp3N!vp5Q5Af3!vm86!v^%V!tA&P!s5%W!vm>P!tF&N!tF3O!x87X!w@:N!v7&P!v7&Y!v7+4!wC'X!wC/!tA$P!wC4!uG57!u8%Z!uG&Q!s5%[!uG>Q!uG&O!uG3P!uG7\!uG:O!uG&Q!uG&]!uG+5!uG'\!uG/\!sS%!uG0!ybAQ!t0&!$iB$S5^!yb4S!yb=!$i_/S5_!yb0!va29!vR%`!sa&S!#3FAT!v^&R!v^3S!v^7a!v^:R!uT&T!uT&b!uT+8!v^'a!v^/a!sS%!v^1!te/U!te&S!te3T!te7c!te:S!te&U!te&d!te+9!te'c!te/c!sS%!te-!xCAU!t-&!$f`$S5e!xC4W!xC=!$f}/S5f!#3#0!v#'W!v#&U!v#3V!#3/5!u|9V!tt&X!tt&g!tt+<!$+G/V!t13W!w27h!vO/h!s~%!vO0!tM3W!tM&Y!tM&i!tM+=Q1N!#^,$5j!sH,O3S5kf0i2M1x!v0$M!sz&!s`3!u/+W!u/3X!u/7lQ4t!u/+l!t>&[Q4vO1!u4>X!u4&Z!sH$!tO+>Q!u%%!s=%!|n'ef0O1Q5kQ5:Q!#GG'NQ5j!#G?&M!#G?2N!#G?+j!#G?%!#G:$!~/'!#as$M!#as,MO2dO3Q5jO3g01_GS5mQ1:Q5j!yt$!u63Z!u6&\!wD&n!u9+@f0!s?,O3i2N1b!w6$Nf1Q2Nf0O6!su5Y!su&!$go$S5o!su+?!{X&!$h1&g01_eS5p!|M>[!ss&]!ss&q!|M4]!|M=\!#Bj6f@Q3D!yE'!ua-!su&\!su41GfAf0O2S5r!s~&[!s~/f0Q2Df9f0Q!#x7$5EO2O2i2O2r!#||$OS5sO4O4i2P3Hms!x&$P!x0%i2Q4__rc!s4$Q!sT$Pi2R4Hinv!s4$R!%l$$n211100001012!#Nr%!sF$Li2S3Hfr!s3$S!sSET2H!%lU$T!sRC!vK&!sL&0!sL-12M000i2U1e!u-$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!uy%Yi2Z4Hsc!#v+$Zi2[3Hs!v$%[i2\3Hw!tX%\f0O1g01`?S5tQ2H!s3%X!$E|/AO2g01a:S5u!$6]-!sA&Q3U!s0$!$7-,Q!$Fe1AO2O3Q2!x/%!sj4C!sj+C!sj0!#8F>E!zw&!%Co4!$IB%2RQ!$Fi2!sV,!{58!%D/:1!t~3DO2Q2U!$?k/FQ4fO3S5vQ2bQ5EQ2dQ39!$AJ'4S5wQ!$@i$!sE$g01a^S5x!sJ$LO4S5y!$A#,5zf4Q5t!#4T%3<Q4fQ39O2S5{!s4'!$BJ+O1e!tT1Q5wO4eS5|!tq&5vQ!t+,!#wr$!sn,LO2S5}O2!sj4yO4eQ!$C3$5vO2S5~O6O6!$Ai+!sL$!uH%5wQ5zO3O4S60eQ60Q!$B~1GQ4iO3S61!sV'y!s_,!uk,62O3S63!$Bw0GQ4iQ6!t%$4eQ64Q!$Br1FQ3EO2S65!$Bd%G!$Bd6!%G{$S66Q3HO3S67Q!$BQ&DQ3DQ!s6$f_!$BQ365!#;#/F!#;#%4q!#:r068Q!$B<466!sb&68!$B<369eQ69eQ3NQ68!u;&SO3S6:eS6;Q6:!$A>$!#yX$p+01HO2S6<!$+V%H!$A9$6=O2Q!$@N$6<Q6=!$%B~:Q4;Q4SQ!$-+,Y!$-+'Yp+01UO!#~H~!#~H,!u]~!u]&VQ!$%#0Y!u]~!u]<O4Q!$$R2Q4YQ5?!$#z$6>!$#Q$6>!$#z95?!$#z$6?!sO&?!$#z16@eQ6@eQ4^Q5?Q4bO2S6AeS6BQ6AQ4dQ4eQ5N!#~H$6CeS6DQ6CQ1LQ!#~F'K!{|&I!#C}2J!#G96kO4S6EeS6FQ6EQ!#~++Q!#~#-5E!s/-!#~0&O3S6GQ!#~,1JQ5O!#}u/!#`G$LQ2BQ!#}V%QO1S6HQ4u!#E5&Q4wQ!#j:,!#j&,4}O9S6IQ63Q4PQ!#iM3!s@$O4S6J!#iM&Q!#iH1!to%!#iC,Q!#i>$5O!#i>%S6K!#iA,6J!#iA$Q!#eH<Q5>Q5QQ5@Q6IO1S6L!#dk2Q5Bf0Q5CQ5DQ6L!xH$5EO3S6M!#4/%5GQ5SO3S6N!#Zt@6I!#Zt8!vp%!#Zt$S6O!#<M,!#Zw+I!tl&P!#[#3L!s@&QO!#d,NL!yb3M!#Ja56RQ!v,0!uh/!#[;&!#lP$6S!uq<NQ6R!uq:L!#?=%N!uq&T!uq46RQ!ui,6R!sv&!ua9!#@Q5!#]X0!se$!#]X'!#]81!xz,X!uk=5WO3S6U!#\\=5X!ub/!#[o,!x;+X!uH-!#[o&!uH4!tZ'\Q6L!#b9,!tZ,RQ5[O3S6V!#[o=5\!tZ0!#[&+!#ah'\!tZ/!#[&%!tZ2!vt7^!vt4!#Zj'!#ZJ1!z-+Q!z-3R!z-7WQ6L!#a1,!ue,!#a$&T!z-'X!#[#=5a!un0!#Z:+!#`;'a!un/!#Z:%!un3!tQ3!#`2&U!tQ'Y!tQ<UQ5c!tQ0!#Y~+!#_E'c!tQ/!#Y~%!tQ0!w?7e!w?4!#Yf'!#YF1!u10!#^Z&W!u1'Z!u1<XQ5h!u10!#Y3+!#]p'h!u1/!#X`%!u11!sx/YQ5l!sx0!#W|+!#]''l!sx/!#WQ%!sx-!v%7o!v%4[!#K3<!%=E/S6[!#\i8[!zj&Y!zj3Z!zj7!|k1!#T&+!#\R0Z!sr3[!sr7]!#5<-]p+01\!uv1!t3%!#V-+!#\8$QO1S6^p!#V6,S6_f!#Px$M!s[:!th+[!th3\!th7`Q6H!th+`!t9&!#\3&S6a!tp1!#8&,\!#8&%^!#8&%!}<,>Q!u&%!s@%!#\906_!#\9/RQ6^!#\9&Q!#\92R!#\9'6^!#\9=Q!#\9,Q!#\9$6^O3Q!#\4$6^Q!#\46^!u4&`!u4&c!u4+!#\4%`!u3+012NS6df1Q2R!#\28]!ss&!%>;$S6!}|,?!zy&!%>U'!#\,?_!sn&!w;%S6f!{i4a!{i=`!{i1g!#\06!u]/!sx&`!sx4!#\#'_!sx1hf0Q!#[b$!wL$!#[[%!s+$!#[S%!s+$R!#ZJGS!sLH!#[>c!tl$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[i2]3Hwl!sw$]!zi$!#Y:$D!#Y:/!#UZ'!#W#,2cQ!#Vz,6i!#T5-jQ!#V8-!sB,f0Q3UQ5}Q5{!#V,46iO4eQ!#Uz@6j!#Uz$keQ6k!#Uz%!#Uj'6iQ!#UW$l!#UW6lO4S6meQ6mQ!#S$$!#Ko$!#K]$!#JsB4oO3S6n!#JcUSO1S6o!#JcMpQ6l!#Jc8p!u;&q!#Jc;!to$!#JG0q!#JGNpO1S6r!#JG?r!#JG,sQ!#J9Cp!#9A'!#Iw<!tD$t!#Iw6!s@$uO!#IwH6RQ!u206sQ!#I5C!tm-!#Hs8t!#Hs3!t]9!#HsCTp!#HsJ!u:3!#HeBp!#HeBt!#He3!u:3Q!#He+r!#He-sQ!#HWCp!#HWBt!#HW3!tL1!#HWC!vX$!#HW=6WQ6r!#H+-sQ!#GmCp!#GmBt!#Gm3!u+2!t:,!#GVBp!#GVBt!#GV3!t:/!#GVC!v>$!#GV>sQ!#G?Cp!#G?Bt!#G?3!tr0!#G?4p!#G?B!#wj3!sx-!#G?C!uj$!#G?'!#Fw<6!z`1!#FL46]!~B/!#Ey&u!#EyCSO1S6vp!#Ey/w!#EyD6`Q6o!t=$!#E92!#Dw0!t$$!#Dw7w!#Dw/TQ6v!#Dw&S!#Dw2T!#Dw+v!#Dw=S!#Dw,S!#Dw%v!#Dw+vQ!#D3$T!#D3,!#Cq0!wS$!#Cq=!#CW0!sT$!us+!#C7F!sX$!#C7'!#Bo~!#Bo~!#BoI!sp$]f0O1n200212N!sq%2!sz$!s'$i2^2b!sy%^!s+$N!s[$\!s[$1!sZ$12!sZ&12U1112K!sN'212O!#uj<f|Q2Af~!w1$S6x!w}/KQ1:Q2IQ1mQ1QO2Q!%?7&Q2OQ1mf}O!#v'7!%=n0!t$&!#I>3f}!#HA0y!~,,e!t{6!tg1C!tM&!t',!sf0i2_3K28!s6$_i2`2K!$nI$`!ws+0!xA9i2a2K!$n{$a!xG7!sR1b3K24!s3$b!#}wDc3K19!s3$c!sSEd3K2!#NM$d!tUEe3K2!ur%e!sSEf3K1!v7%f!sSEg2K!u%%g!sREh2K!s~%h!sREi3K3!$Q6$i!sSEj3K3!s3%j!sSEk3K2!u%%k!sSEl3K2!s3%l!sSEm3K1!y\%m!sSEn3K1!y]%n!sSEo3K1!x-%o!sSEp3K1!s3%p!sSEq2K!t#%q!sR=i2r4Hopw!sN$ri2s2H7!s2$si2t2HK!s2$ti2u4regs!s4$ui2v3!sY'vi2w1m!s1$wo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_FAR : forall SV m ob regs,
  KR regs -> MEMI SV m ob ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x550)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (brk_mem m ZP S BAD (Some MSG_invalid_distance_too_far_back)) s6p_rom)
   /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob regs HK HM.
  pose proof HK as HK'. destruct HK as (K2 & K10 & K12 & _). clear_layout.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x550)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  symex_reg HR (5%bv : reg) as A5.
  destruct (brk_msg C SV m ob MSG_invalid_distance_too_far_back R ltac:(rewrite (Hfr 10%bv eq_refl); exact K10)
              ltac:(rewrite (Hfr 12%bv eq_refl); exact K12) HM ltac:(rewrite A5; reflexivity)) as (R2 & Hms2 & Hfr2).
  exists R2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
  intros r0 Hr0. rewrite (Hfr2 r0 Hr0). exact (Hfr r0 Hr0).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_W1h : forall m opw len regs,
  KR regs -> x_wnext X = 0 -> getr regs 7 = zw opw -> getr regs 26 = zw len -> 0 < opw <= x_wsize X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x3a4)) : word) m s6p_rom)
              (mkst R (if opw <? len then ((waddr! (AddrP.f_inflate_fast + 0x3bc)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x418)) : word)) m s6p_rom)
   /\ KR R /\ getr R 1 = zw (WB + (x_wsize X - opw)) /\ (opw < len -> getr R 25 = zw opw)
   /\ (forall r, reg_in r [1; 25]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Ifw4p ()) [] "#+0]p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Ag006bS1Bp,1sO1g008>S1C!s4+9[S1Dp,3LFXp,3DFXp,1Sg00:i!sI%O4S1EQ!sI8<E!sI,Ff0O<S1Gg00=bS1H!uT%KEQ1AO1S1Ig00C:S1JO3Q1HQ!v>$><S1Kf2g00?>S1LQ1>g00?aS1MQ1<!s%$!v%&NO1S1Og00@?S1Pg00@[S1QQ1>Q1OO2dO3O2g00A>S1Rf4O1!t1'Q1Kf3Q!t#$Q1M!vz$<!s+'!t$&SO1S1T!s2%UQ1PQ!s}&U!s}&Q!sx'g00BCS1Vg00B^S1WQ1Jf6O2g011IS1Xf6g00HU!uc&YO2O2Q1Wf7g00CXS1Z!tN'!tE&[Q!uZ&!yV$\O1S1]O2S1^O2S1_Q1VQ1XQ1Jf7O2Q1_O2f6Q!xiBQ1AQ!xQ'Q!xL'Q1EQ1Ff7O<!sy$!v2'8!v2'[Q1PO3S1`!u_$!t-$!v\%!sS7!u7%!zT$aO1!s`&b!s`'ZP!s`C!w1$c!s`+d!s`&1S!s_@<Q!xl%e!s_+f!s_$g00D5S1g!u}$g00DR!wB$O2O1S1h!sw>6!so+i!so$Q!sj$P0g00Ei!sj-j!uDAaO1S1k!sr+l!sr3G?!sr-m!uWA2!uZ&n!y3%o!sz&p!sz&YO1S1q!t]AeO1!tZ+r!v?'Im!tR%1S1s!tPAeO1S1tO1S1u!sk&v!tK&IO1S1w!sd>!{$$x!s\&y!x}'WB!xDC4O1S1z!u'+{!t>&EO1S1|!ucAzO1S1}!sa+~!sa&FO1S20!saA<!{$%21O1S22!si'23!vQ'L]S24g00M;S25g00NCS26g00NoS27!}u$!|t+O3Q!s9&!xS$28!uf@!t@%9!t@+:!u'%24Q25Q26!sq'!}q+!t+3;!vlAzO1S2<!t++=!zM,1S!ur'2!ux'!s%2T!#:;$!s$2!tD$>!vlAcO1S2?!tD+@!tD'!{n%WBg00OMg00P_S2AQ1I!s^$!uI&O2!s4/S2B!t9>=!t1+C!vU&!v9&1S2D!s^>S!s^+E!ti&MQ!|t&2FO3!uN<n!|\,2G!s`&[O1S2HO3O2!s$Cg00Q<S2IQ1?!s%$Vg00QVS2Jg00RZS2Kg00SbS2Lp,2fxf:!tJ$9!wl-!w`+!s5+!x+/2Q2<O1S2M!wo%S2N!s/'O!x11S2P!u:&Qf=g00TdS2RO5Q!tG'0g00Z7S2S!#<|$ZWS2Tf<f;O2!t`7!tf'!t45U!t4&V!s]4!u67!t}'!sl3W!sl&Xn010!s#$20000f=Q2RO5!xS&G!xY00!w|-3!ww+YO2S2Z!#74'WBQ2AQ1Yf<!wd$!#4D&W!u`'!ss'1!|_1c!td%!#;h%2\O2S2]Q1Rf=O1O3!#CO$Q10Q1>O1S2^Q1HQ2Sg01V5S2_!vy$_GS2`Q2^Q2YQ!s/&\g00_gS2aQ2^O1O3O3S2bO2g01ZSS2cO3S2d!t`,2f1O2S2eQ1Kf<f1O2!tF'i201rpB1120!z2'i211RpB0121O2f7!sk,:Q!#=t?;Q!#=Y?;Q!#=>>;Q!#<{$h!s>5iO2Q!#<13;Q!#;n$m!s>5pO2Q!#;&3;Q!#:j$s!s>5vO2Q!#:53;Q!#9w?;Q!#9\$|!s>5~O2Q!#913;Q23O2Q!#8#3;Q2:O2Q!#793;Q2=O2Q!#633;Q2@O2Q!#583;Q2CO2Q!#4p3;Q2EO2Q!#4P0;Q2GO2Q!#40H!su0<!xQA<!xQ@<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQA<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ7<!xQMQ!#9T,Q2JQ2K!#7|'>Q2QfAQ!#880Q2SQ1:Q2Tf@f?O2Q2VQ!#6g3A!#6g9!#6J6@!tU$!#6J+!s|%!sV&]Q1RfA!#5},2^Q!#5-'!#4}$@!#4}-!#4x0!#4s'0!v8,>!{%A?!{%@?!{%:?!{%:?!{%:?!{%:?!{%:?!{%:?!{%A?!{%:?!{%:?!{%:?!{%:?!{%:?!{%:?!{%:?!{%7?!{%N!ss/@!x0@@!x0:@!x0:@!x0:@!x0:@!x0:@!x0:@!x0A@!x0:@!x0:@!x0:@!x0:@!x0:@!x0:@!x0:@!x07@!x0K!#41=BQ2QfE!#41;Df!t]$!#415E!#41MD!tU$!#41+!s|%!sV&]Q1RfE!#41?D!#B<$f!#44LB!zc@C!zc:C!zc:C!zc:C!zc:C!zc:C!zc:C!zcAC!zc:C!zc:C!zc:C!zc:C!zc:C!zc:C!zc:C!zc7C!zcL!sq/D!wh:D!wh:D!wh:D!wh:D!wh:D!wh:D!whAD!wh:D!wh:D!wh:D!wh:D!wh:D!wh:D!wh:D!wh7D!whI!#3K=FQ2QfI!#3K;Hf!t-$!#3K5I!#3KMH!tU$!#3K+!s|%!sV&]Q1RfI!#3K?H!#@VPF!z@:G!z@:G!z@:G!z@:G!z@:G!z@:G!z@AG!z@:G!z@:G!z@:G!z@:G!z@:G!z@:G!z@:G!z@7G!z@J!so/H!wN:H!wN:H!wN:H!wN:H!wN:H!wNAH!wN:H!wN:H!wN:H!wN:H!wN:H!wN:H!wN:H!wN7H!wNG!~f>JQ2QfM!~f<LfKO!~f9M!~fNL!tU$!~f,!s|%!sV&!~f$M!~f@L!~fQJ!y~:K!y~:K!y~:K!y~:K!y~:K!y~AK!y~:K!y~:K!y~:K!y~:K!y~:K!y~:K!y~:K!y~7K!y~H!sm/L!w4:L!w4:L!w4:L!w4:L!w4AL!w4:L!w4:L!w4:L!w4:L!w4:L!w4:L!w4:L!w47L!w4E!~2>NQ2QfQ!~2<PfOO!~29Q!~2NP!tU$!~2,!s|%!sV&!~2$Q!~2@P!~2QN!yd:O!yd:O!yd:O!yd:O!ydAO!yd:O!yd:O!yd:O!yd:O!yd:O!yd:O!yd:O!yd7O!ydF!sk/P!vr:P!vr:P!vr:P!vrAP!vr:P!vr:P!vr:P!vr:P!vr:P!vr:P!vr:P!vr7P!vrC!}V>RQ2QfU!}V<TfSO!}V9U!}VNT!tU$!}V,!s|%!sV&!}V$U!}V@T!}VQR!yJ:S!yJ:S!yJ:S!yJAS!yJ:S!yJ:S!yJ:S!yJ:S!yJ:S!yJ:S!yJ:S!yJ7S!yJD!si/T!vX:T!vX:T!vXAT!vX:T!vX:T!vX:T!vX:T!vX:T!vX:T!vX:T!vX7T!vXA!|z>VQ2QfY!|z<XfWO!|z9Y!|zNX!tU$!|z,!s|%!sV&!|z$Y!|z@X!|zQV!y0:W!y0:W!y0AW!y0:W!y0:W!y0:W!y0:W!y0:W!y0:W!y0:W!y07W!y0B!sg/X!v>:X!v>AX!v>:X!v>:X!v>:X!v>:X!v>:X!v>:X!v>:X!v>7X!v>?!|F>ZQ2Qf]!|F<\f[O!|F9]!|FN\!tU$!|F,!s|%!sV&!|F$]!|F@\!|FQZ!xn:[!xnA[!xn:[!xn:[!xn:[!xn:[!xn:[!xn:[!xn:[!xn7[!xn@!se/\!u|A\!u|:\!u|:\!u|:\!u|:\!u|:\!u|:\!u|:\!u|7\!u|=!{j>^Q2Qfa!{j<`f_O!{j9a!{jN`O!{j1!s|%!sV&!{j$a!{j@`!{jQ^!xTA_!xT:_!xT:_!xT:_!xT:_!xT:_!xT:_!xT:_!xT7_!xT>!sc/`!u[:`!u[:`!u[:`!u[:`!u[:`!u[:`!u[:`!u[7`!u[;!{/>bQ2Qfe!{/<dfcO!{/9e!{/NdO!{/1!s|%!sV&!{/$e!{/@d!{/Qb!x3:c!x3:c!x3:c!x3:c!x3:c!x3:c!x3:c!x37c!x3<!sa/d!uA:d!uA:d!uA:d!uA:d!uA:d!uA:d!uA7d!uA9!zL>fQ2Qfi!zL<hfgO!zL9i!zLNh!zL2!s|%!sV&!zL$i!zL@h!zLQf!wq:g!wq:g!wq:g!wq:g!wq:g!wq:g!wq7g!wq:!s_/h!u#:h!u#:h!u#:h!u#:h!u#:h!u#7h!u#7!yp>jQ2Qfm!yp<lfkO!yp9m!ypNl!yp2!s|%!sV&!yp$m!yp@l!ypQj!wW:k!wW:k!wW:k!wW:k!wW:k!wW7k!wW8!s]/l!te:l!te:l!te:l!te:l!te7l!te5!y<>nQ2Qfq!y<<pfo!y<:q!y<Np!y<2!s|%!y</q!y<@p!y<Qn!w=:o!w=:o!w=:o!w=:o!w=7o!w=6!s[/p!tK:p!tK:p!tK:p!tK7p!tK3!x`>rQ2Qfu!x`<tfs!x`:u!x`Nt!x`2!s|%!x`/u!x`@t!x`Qr!v{:s!v{:s!v{:s!v{7s!v{4!sY/t!t1:t!t1:t!t17t!t11!x+>vQ2Qfy!x+<xfw!x+:y!x+Nx!x+2!s|%!x+/y!x+@x!x+Qv!va:w!va:w!va7w!va2!sW/x!so:x!so7x!so/!wP>zQ2Qf}!wP<|f{!wP:}!wPN|!wP2!s|%!wP/}!wP@|!wPQz!vG:{!vG7{!vG0!sU/|!sU7|!sU,!vt>~Q2Qp+01B!vw;p+01Ap+01@!v}9!sc,!w$H!su$!w'1!t00!w1-!t$$!w4?!s_$!w7Q~!vH6!tI$!vK,g01`Xp+01C!tO%2g01a:S2g!ty&!s='Q1!sL$B!s:$O2!vI&!sD'O3!s7&D!sF&S2hQ2SQ!sm+E!sC$!sm+!sM$E!{g?p+01F!wt&!$A28f!wg<!$A-Jg01bPS2!%'d%p+01H!wr5Hp+01G!wr5I!wrC!$AHF1!t3&F!v-&g00[4S2jg00[US2kg00\^S2lQ2!sy%g00]eS2m!sU$g00^jS2nQ1;Q2`Q1;!tx$!s1,F!s1%Q!uW'!s@&!us%aQ1;O!$k?%oO3O3g00`GS2p!s0$aOS2qg00bSS2rO4S2sO3S2tg00cXS2uQ2cg01a^S2vg00f3S2wg00g<S2xQ!s%~xg00g[S2y!$nP$zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JQ2wQ2xQ!s4%KO1S3LO4S3MQ2aQ2kO1f0Q1Wg00iCS3NQ2sQ3JO2S3OQ!s4&LO2S3PO2eQ!xk,!s?$MO4eg00jHQ2kQ2tO2S3QO6g00jiS3R!sQ/2`Q2kQ!tA,O3S3SO4S3TeQ3Tg00l1S3U!sm$!t1'IQ!yq%FQ!yl2H!yw0!yF$Q2pO3Q2qQ!y7$3VO3S3WQ3Sf0O4Q!tX+IQ3VQ!tE%XeQ3Xg00m@S3Y!#4=/G!$sw&OQ1PO3O2S3Z!|t/!#8L-!sV0U!sV+[!sV&H!u^%\!sY6pO2S3]Q1R!{w+!sR%^!sR6yO2S3_!#f9-S3`g00m[S3aO2S3bO2S3cO2p+01DQ3YQ3\Q3cp+01C!s4$^Q3bfc!s1$`Q3afWQ1PO4!s$%!t>,!u]$!xa$m!vy&!w=1I!wH0!w=7d!yO$!vC1!v'$Q3NQ3d!y_$!sD2]!sD,!zc&!z^$eO1S3f!sT4_!sT4!sO$gO1S3h!sT&3a!#5/&S3ieQ3ieg00n7Q3d!uL&`g00o@S3j!%:i$o`S3kO2S3lg010iS3mQ1;Q3kQ1OQ3JO4Q2`Q3lQ!s=,UQ3L!s=6oQ3f!s=6xQ3hO4Q2aQ3l!#59$O3O3S3nO3S3oeS3pQ3oQ3Y!u\$XQ1Jp+01!}5$q!#75%JQ1^O2S3r!#?`%!sN-IO2S3s!sN&I!sN&!}=$u!sQ/!yz,2S3vQ1W!#7++1ZQ1[Q1uO2S3wO2S3xO2S3y!t70!z4$2S3zQ1W!#7W$!s\&!$}%$tO1S3{O1S3|O2S3}O2S3~O2S40!wR$S41O2S42O2!z?$qQ3rg011eS43Q1[Q!s[$44Q1WQ1JQ1[O2S45!u,&3|O2!s?&3}O2!#:['000S46!sK&!sY%7Q3ag012MS48!s}%f1O3pB0000i222HapB0122S49Q!sS$!t1'!s~/!sF$:Q!tg%1MQ17O1S4;O2S4<Q!td+4;!td+!u~%!sH%=O2S4>!tr1?!t:&!tb%4;!tb,!t\'@!t\0!sk%A!t_1B!t_']O2S4C!tW,1]!tW,^!v=3D!tI01]!tI5E!tI0!sh0!sF$F!v#-8O1S4GO2S4H!v#-G!v#3!sH$I!tY3J!u|1G!tY5K!u|1I!tY3L!tY'uO2S4M!uy-u!y8,w!tF3N!uy1u!tF5O!xz1w!tF3P!tF'!%7d&2S4Q!tL-!s=+!u}0!sT/R!tc3S!tc1!sQ&!ti5T!v11R!ti3U!ti'B!t;,V!ti-B!ti9!sT-W!ti3X!ti1B!ti;Y!ti1W!ti3Z!ti%g0131S4[!t@,\!yR-[!tn8!sT/]!tn3^!y^1[!tn;_!tn1]!tn3`p-0Q1;Q2ag014JS4aO1g0156S4bQ!s3'VS4cQ1;f!tY$dg0164S4eQ1;!sE$6RS4fg0176S4g!s;'7aS4hg018@S4iQ4ig018`S4jg019@S4kQ!sQ&Q4hQ!sG$Q!sB%dS4l!sB::HS4mQ1;g01;3S4nQ1;Q1JO2S4og01;VS4pg01<=S4q!sA$3O2S4rO4g01<`S4sO7g01=@S4t!t/7f3O6S4u!sK%dS4vQ4iO1Q!t\9Q!tW$Q!tG$>FS4wQ4rO4Q4sO7S4xO8g01>m!s_,jO2S4yg01?Of0f2g01@AS4zQ2Sg00daS4{O2S4|Q!%6_&@[f0f2O2Q4{O3dg01AG!uc%f1O3O4S4}i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y+$6i274__p!s4%7!xo&1V!z;%f0O2f!zI$X!t?%2S4~!yJ-6!s+$7f0!#P?%[!#<?,!s6$p+01TO3i287__arith!tR$8i297__sat65!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%70!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%8!tx%Hp+01BO4Q3YQ3uQ4!#>P$sQ3tQ44Q46Q49Q4:Q4<Q4?Q4@Q4BQ4CQ4DQ4EQ4FQ4HQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4SQ4TQ4UQ4VQ4XQ4YQ4ZQ4\Q4^Q4_Q!~P-!~>$Q!~F&Q4dQ!~2&Q4f!{[9!}l8Q4xQ4uO7Q!|A+xO8Q4yQ4}!u_$!w+%!vy%5!z?%!z74X!z7/!z,;Wp+01Z!#=3$+01Zp+01RO!t,%!w<%!w1%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!w[~!w[yu!#4iArQ4pg01AfS5!tH$!#6N%[O2S51Q11Q1\O1O3!#5+&52!xP-52!xPRf1Q1Wf0!x&$O2Q1Wf1!#BC2!#3^-!#IH%Z!xW~!xW<!}H&yQ41!s/$vQ3xp,7Hwsize0!s0+1!sN%40Q3a!sN$zQ3~p,3HW0!yA~!yA$!vq$!s%-2`Q4ag01cjS53g01dVS54!#;n$e?S55!sJ$zO2Q!s<$Q!s7&xQ2yO1O2!s6'yO2S56!#\^$1ehS57O2!zM'O3Q!#>L+fTS58!so$8!t3%g2S59!y~$f5!s;%Q!s63!#>}$5O2S5:f5!sE'!#S{$f1Q!sv-!sW03O2f2!sT,!su24O2!sr1!s41!|GD!#=p@Q4wQ!#?/$22O2!{m&!#5:+!szb1<Q1aO1!t#v\!szhg01gPS5!yv$4r!t&'zO2S5<O3Q4pQ!#3<$!#31$3{O1O3S5=!uDm5<!sr4!#4}CQ!tO+O8!s$'!#4U@i2I4__x!#fu$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x!s^%LQ!}92!#:_$4O2S5>Q!s%%1WQ1gf3f4O2Q3}!#B-'5!#5U$5!#Ts3!s+8!#5m&I!s+$J!s+$K!s+$Lf0!%iy,!%j3&!#I~&g01h3!x5%iF!#B|',2WBp,:Hdistbits0p,9Hlen!s2&6H!s/&3HW1p,4HWN0O!#6b$!#6t~!#6t&!#_m1!#>T%g01BIS5?!#_o%H!#_o2J!#_z/!#_o55@Q3IO2S5A!#Mu$5A!#9|'!#[[,5?Q5@Q3KO2S5B!sO&B!sO>eO2S5C!sO&CQ3w!sO;gO2S5D!sO&D!xd$O2!#_~-5EeQ5Eeg01CNQ5@Q2`Q3jg01DXS5FQ1;O2S5GQ3mQ!s4$Q3IQ1^!#_A$!s=0K!s=9eQ3w!s=6gQ3}!#_o$5GO1S5H!#_r'5!vJ$JeS5KQ5JQ1PQ3aeQ3aeg01E7!wL&I!wL3K!wW0!wL5Q5HO2S5LeS5MQ5LQ1Pg01FA!#hY%M!s}&J!s}3L!t00!s}62a!vK%GKS5NQ2SO2O1S5OO4S5PeS5QQ5Pg01HRS5Rp,2fxQ2Kg01I_S5SQ33Q2`Q2SQ2cQ2aQ2S!#4r$Tg01JkS5UQ3nQ5IQ5O!uW2M!tn0!tc$S5VQ2p!td%Q2P!%aZ%2P!%vk&9Q2PO2dO3S5Wp+01NQ2Rg01L4S5Xg00h:S5YQ2UO1S5Z!xo$kQ2wQ2y!#rx$3kg01jaQ3hg01kjQ4;g01m3Q3f!#nZ$5[!y_%\!sa-zO1S5]!s7-{O1S5^!s7-|O1S5_!s7-}O1S5`!s7-~O1S5a!s7&3J!s/'h!sI,3!w5$b!s7-3O1S5c!s7-4O1S5d!s7-5O1S5e!s7-6O1S5f!s7-7O1S5g!s7-8O1S5!tE/9O1S5i!s7-:O1S5j!s7-;O1S5k!s7-<O1S5l!s7-=O1S5m!s7->O1S5n!s7-?O1S5o!s7-@O1S5p!s7-AO1S5q!s7&!v@,L!sI-D!x2'!s4$E!s4+3!uh/G!sK0HO1!{?$k!#jA+!y{%r!s5/!s$KS5s!#Z{$M>S5tO1Q2xQ3gO1S5uQ!~u3I!%iN3!s%88!%iT6O1S5vO1S5!#3v6KQ!s=8e!t>I!s%'5v!tG9!tM'xO1!#5B7!t3P!s%Y5xO1S5y!tn?!s$ES5z!u872y!u8&!sE$1S5{!sJ6!#IE$Q!sB8z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!to932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=%!#?g+!s$cS5|Q2aQ5N!#6C%jQ5NQ5N!#>W$}!sA2!s%&kQ1;O2Q5FO2Q3k!sQ%~O9S60Q3SQ4z!#?J$NES61Q4b!$'9$2S62Q3mQ!s9,Q!sU$O4S63O2Q1HQ62g01OOS64Q2KQ!#?X$4{Q5TQ5Ug01PQQ2P!#?K$g01Q^Q1;Q5VO2Q5OO5S65!$+L'8Q63O3dQ4|g01R>S66Q10f0O1Q10f1O1Q1!#~R$0f2O1f1f0!$8b%;g01R\S67f3f2O2Q!s/$1O2O3S68!#K%$!sN%Q67!%w/$!s/%0O2!sh&0f3O1!sA$!$5C%S69Q68!sB&4O1!t$$!sB&g01SFf2!tO%f0n20!$7e&12!s-%0i2M2b!#N'$Mi2N2b!#hQ$Ni2O1n!s1$OS6:Q!uW469pB112M!s+$N!s+$OS6;f0Q19Q2QQ1RQ2PO1S6<Q4zQ1;Q2P!wI%!uR$!sK%!uT$Q19Q6<O2O3dO4i2P1HpB212PS6=f4f3!u4&L!$:[-g01SjS6>!#Ez%L!#Ez2NQ!#DH-!#KG56?g01U0S6@Q60O1S6A!wh%VQ!%|A&Q!%|<$1W=S6Bg01XFQ3ng01YOO2S6CQ6AO2O2Q2cO3S6DQ!$:+1N!xB'E!#PE,0!u0%[3S6F!#H4%OQ6?Q60O4!$<}4LQ!#En$OQ2RO5S6G!$=$,!$,;$!u;$\8S6H!u;&IO2O1g01];S6JQ6?!se$g01^CS6K!sJ&LO3!$=F%!$;c0!$>Z/!vx+M!vx3O!w'0!vx7MQ!vk0!v:5O!v:'N!v:2Q!v5+PQ6M!v5:M!$@4%P!v5&O!v55MQ!v$%Q6JQ6M!sv&!un9!$AH@N!t:&!%D+$S6P!$AK-V!s@,!$EsE!$A,-!%DO1!s9$!v7$O!$A,3!%DX?!s_$!$A,:S6QO!$E|/!xG1O!xG3Q!s1,P!xG9R!xGCQ!xG'S!xG<RQ6R!xG:O!w3&R!w3&T!xG5R!xG/R!sv&!xG3!u]0P!u]3R!uh0!u]7UQ6Af1!u]51K!#7P$!uc&R!uc'V!uc<SQ6U!uc:P!uc&S!uc&W!uc+1!uc'U!uc/U!sv&!uc1!z|AR!t2&!%AR$S6X!z|4U!z|WT!z|5T!tl$!z|5U!z|C!%B%;S6Y!z|0!x?+R!x?3T!s1,S!x?9ZQ6Af3!x?86!x?-U!x?'[!x?<V!tS&S!tS3U!t^0!tS7\!xw:S!wk&V!wk&]!wk+4!xw'\!xw/\!sS%!xw3!uQ57!uQ-V!uQ'^!uQ<W!uQ&T!uQ3V!u\0!uQ7_!uQ:T!uQ&W!uQ&`!uQ+5!uQ'_!uQ/_!sS%!uQ0!{HAV!t0&!%?x$S6a!{H4Y!{HWX!{H5X!tj$!{H5Y!{HCXf1O2S6b!{K9c!{K0!x029!#D+$bO3S6d!x#<Z!x#&W!x#3Y!s1,X!x#9e!x#:W!vu&Z!vu&f!vu+8!x#'e!x#/e!sS%!x#1!tr/[!tr&X!tr3Z!t}0!tr7g!tr:X!tr&[!tr&h!tr+9!tr'g!tr/g!sS%!tr-!yqAZ!t-&!%=K$S6i!yq4]!yqW\!yq5!~0$[!yq5]!yqC!%=z;S6j!#6;0!wN']!wN&Z!wN3\!s1,[!wN9k!wN:[!vF&^!vF&l!vF+<Q!$N'-[!tA3]!tL0!tA7m!x-/!sk$^!x-1!tZ3\!tZ&_!tZ&n!tZ+=Q1R!#fJ$6o!sH,O3S6pf0i2Q1x!vM$Q!sz&!s`3!u<+\!u<3^!uG0!u<7qQ5Z!u<+q!tK&aQ5tO1O3S6r!uD<]!uD&`!uD&s!tb+>Q!u<%!s@%!xp'ef0O1Q6pQ6:Q!#NE'VQ6o!#N=&U!#N=2V!#N=+o!#N=%!#N8$!#42&!#jP$U!#jP,!&b=$Q6oO3g01_GS6tQ1:Q6o!zX$!u93_!u9&b!u9&u!u9+@f0!s?,O3i2R1b!wI$RS6vf1Q2Vf0O6!sx5^!sx&!%?-$S6w!sx+?!}M&!%?H&g01_eS6x!~B>`!ss&c!ss&y!~B4c!~BWbO2S6zO2S6{O1S6|!~K/b!tq$O2S6}!~N3c!~NCb!#9A$~!~Q870!~Q'f@Q3Y!{/'!w8-!uI&b!uI/!&eq\@O<S7!#X4':Q!&7$$YO2!v7>aO2S7!#5V3a!wQ$!#5V'1KfAQ2\!so$!vl%!v591KfB!#@q,a!#5c8S73O2S74f0Q3YQ71Q73g01n<!un[p+01_f@Q2bQ4|p+01Wf8OAS75g01oNS76!v&+!&U82!&kg&!&\%&dO3Q2^eS77O2S78!#3m/_!#3m2a!s1,`!#3m779g01olS7:Q5sQ77!#9]$!wR-g0211S7;Q72Q4=!sE%S7<f<Q77O1S7=Q4zQ1:Q7<O2S7>O6!w,&78Q7<O3S7?Q!uS+A!uS&2[!uN,2[!uI-@O2S7A!uI0`!uI3b!uT0!#y=5!uA&@!uA+!x|&f=Q7@O1!t~&!y;,2!u&,A!yR/Q!$d,,fB!zb$S7B!ze>cO2S7CO2S7DO1S7E!zk/c!s}%2S7F!s{,C!zn/d!zn,S7G!~$1f!zk&c!zk5S7HO2Q!#6L$!ti-7;Q7C!$Y+$7IO2S7JO1!sI$HQ1:!#Rw$!u<:dO2S7K!|{%!#6X$g021QS7!$/N$!t4%RQ7JQ7D!#8p%1:!|v&1RO2S7Mg021nS7N!tQ'g01`?!#99%4=Q1JO3S7OO1S7!#9$$;Q7KQ1gg022OS7QQ4=g022lS7RQ7K!z4&!uH$!s3%S7S!u|,g023IS7T!sC'Q4>!w<$XQ1JQ7;!uT3eO2S7U!sm&VO2Q1WQ7V!t2&!sx+40S7WQ!sN&Q1W!u+&2S7X!xA%Q4=!t'6fO2S7Y!t'&ZO2Q1XQ7Z!s`$!t'/WS7[Q!sN&Q7O!uy'R!su3gO2S7\!su&]!vU$!sk+5=S7^Q!sD&!sk-!tb4hO2S7_!sk&`Q7_!#5k'7RQ!s?&!s`9iO!~P%S7a!x#$!$@V~!$@V41!$@_125cS7b!$@D$g026OS7c!s1%78!sM$!&mR&S7d!$@T%30O2S7eO3Q56O3Q53!sd+7Y!s-%8B!t3$MQ5!$A4%6O3S7f!$AR/32!$Ac13!t3$g!$Aa&~O2!#nk$Q57!zg$!u#$Q!tz'Q7e!tM1Q!t-33!t-+!uH$Q7dQ7gO3!se-!t7%{!t7'!t9-!$Bp&!$Br+!$Au5!$Bd08!$Ag%7O2O4f4!sD':f8!$At/2!s]4!$Bp48O2!s\/!sh1!$CR-!sj&3!sz:!st%6!st1!$8L%!$C>B!$?:Y!$@A017O1O3S7h!$?M3k!$B_a2!zT+i!t&+!sc?7iQ4pQ!tW+O7O8!$AvC!s=8g028!u3V7hg029OS7jQ4o!tS'6!$BUGg02:6!uw$!$FS'!uq&k!s9'4O2S7lO3S7mQ7jQ5;!s]&Y!tI%!$H1&MO2O3Q7i!$Q#'!u{F!woZpQ7l!w_IlQ4wQ7k!w_+!$Hsk2?!$Iot29!szi7k!|94tO!$U_+!$Kolk!t~6!sc?!$KS'7iO3!yb+!s7$m!yM-!s$/!$WJEI!s+$J!s+$K!s+$Li2S4__x!sF%Si2T4__x7!s4$Ti2U4__x8!s4$US7nQ!#:c:!#?{,f!$XB%2!#?[/Q7Og02;<!#B#&H!x4$Af4!$JB$gQ7QQ4=f9O2f3!#A3+!#?s%!$Jh&Xf5f4O!t-$!t8$9O2S7oQ7oQ1Wf7Q3w!s@+:!#U%'1gf7f8!t2$f7Q2Af9f:O2!#E</!s+G!$Kb=!s+$S!s+$T!s+$US7pf0fB!$Ky=p+02!%5$+fAp,2WBfFfGp+024!$K}=!$Z/&!$L/'O!$KJ$!$Kz~B212Hi2V2r!$fK$Vi2W1q!s1$Wi2X2H!z,%Xi2Y2H!$hF$Yi2Z2H!$hc$Zi2[2H!sa%[!s+$PO8Q7Bf1O6Q3YQ7GQ7HQ7Ff1i2\2_H!z+$\!#J?$f<f1g02;Yf1Q2b!#Pl$f0O5S7qO2i2]2Hr!sU$]!s+$VO4O4i2^3A2!$iB$^i2_2A!tU%_!#<_$i2`3Hms!s9$`!t\%i2a4__rc!s4$!$~l$`i2b4Hinv!s4$bf1f0O2n211100001012!s/$0!$t$$Pi2c3Hf!tY%c!sSEd2H!&}q$d!sRC!s+$1!sL'0!sL-12Q000i2e1e!u-$ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!uy%ii2j4Hsc!we%ji2k3Hs!v$%ki2l3Hol!tR$l!$-`$Xp!%A;&FO2Q2j!%7d$Q2uQ4{Q2vQ3JQ3LO4S7rQ!%8p,XQ3PQ3O!%8U47rO4eQ3QO6Q!%8C6!sl,O3S7sO4S7teQ7tQ!%8>$3WQ7s!%7N5!sP%ueQ7uQ!%03$!$OE$!$NL$5QQ5PQ!$M9+Q!$M4-4{!$M4,7vQ!$M/3!$Lj1!$LP+Q5XQ5YQ2WO1S7wQ!$F_'!$LF+Q!$Kz'!$Kr'!$Kj'!$Kb'!$KZ'!$KR=!$KJ'!$KB'!$K:'!$K2'!$K&'!$Jz'!$Jr'!$Jj'!$Jb'!$JZ'!$JR'!$JJ'!$JB'!$J:'!$J2'!$J&&g02<eg02=nQ4;Q5[O2!%/O$!$I8Y7x!#g,&Q5uQ!$;#,!$:o,5~O9S7yQ7sQ4zQ!$::3!s@$O4S7z!#8U$62Q!$:51!xI%!$9m/7z!$9m$Q!$5t<Q6>Q6?Q6@Q7yO1S7{!$527Q6BQ6CQ7{O!$4v'7|Q!$4_3Q!$4Z07y!#m\'!$4@7Q6H!tD&}!#jT'!$46$Q6K!s@&~O!$41H6MQ!u207|Q!$3:B!tm/!$2x7!te-!$2x%!t]:!#se5!$2^0Xp!$2^-!$0|:6R!u:5!$0,A!u:/!$/k7!u:-!$/k%!u:4!tL'UQ7{!$/3,7|Q!$-nB!tL/!$-T7!tL-!$-T%!tL2!vX7X!vX4!$-:'!$+X46ZQ7{!$'x,7|Q!$'[?6\!u+0!$&a7!u+-!$&a%!u+3!t:,!$&D>6_!t:0!$%J7!t:-!$%J%!t:0!v>7a!v>4!$%0'!$#K47|Q!$#7?6e!tr0!#~=7!tr-!#~=%!tr1!#~=06g!sx0!#}C7!sx-!#}C%!sx-!uj7i!uj4!#}%'!#{G<6k!tX0!#zM46m!tX/!#ym%!tX0!s`%!#yS2WO1S80p!#yS-81f!#@n$!#yN=6qQ7w!t=%!#xY1!#x?/!t$%!#x?681!#x?/XQ80!#x?&!$--&!#x?'X!#x?'80!#x?=W!#x?,W!#lE$80O3!#hl%80Q!#wI$X!#wI,!#w/0!wS$!&7Q'!#w&4!#vh0!sT$!#vh'!#twF!sX$!#tw'!#r</Q75!#ng%!#pb'79Q7:Q7x!#o}+7<Q7=Q7>O6Q7?!#m6/A!#m6$82Q!#w^&!#wO'!#mT$!#lW+!#wV,S83!#tJ2C!$13$!#wS1S84!#lT96z!#PV%S85!#lQ07E!#l/&Q!#l&185Q6{Q7MQ7N!sf'Q!#kQ+C!#P}'Q7R!#l1&O2Q7I!#Q/,7T!s@'!#k70S!#jN$7S!#R<1W!#kf'!#ja/V!#jC%V!#jC/Q7[!#kC'!#j>-!#jR&!#j$+Q7^!#jh5;!#j7+\!sP,]!sB$`Q!#iB~!#iB%7nQ!#RAG:!#RA:3!#RA~!#RAZ!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#Qv+82!~D$3YQ83Q84Q6}!w<;g02?7!wx+!y^&\O2Q4A!s4'aO!${d/!%5}q1!%6$4!#j]<2!#i~52!%,p12!#jh2!s@/!st>!sz&d!ss;!t#1O!%-Sa!#e|'\O1O2S86Q4p!#i,,}!s<%7!#`yf87Q4wQ86!sr4!%Gc84O6!#`?O!%8i';Q1Wf0!$'d$X!$]\$f4!yP/!#]@37f!%pV,T!#7M,25O1O3!#\]$+025fBf^O!#Y+$!#\:~!#\:%m!%Cd%!#Z9$mi2n2Hc!ub$n!#[?%;f1Q7q!#;9%!#Z},!sW$!#Zj%!s2$!#Zc%!s+$!#Z[%!s+$b!#YRGc!sLH!#ZFc!tl$!#ZG$!%KL$g!s+$!%Ic$i!s+$j!s+$k!sp$lf0O1n200212R!sq%2!sz$!s'$i2o2b!sy%o!s+$R!$BQ@B!$75%!'B_:h!%t/:!'B\Mp!%un$!$422!%vF&!s_'!$7:&E!$7:BDf!%s|Cei2p3K2!#hl$pi2q2K!|C%q!wN+0!wt9i2r2K!|u%r!wz7!sR1s3K2!%5-$s!#`iDt3K19!s3$t!sSEu3K2!#@Q$u!tUEv3K2!ur%v!sSEw3K1!v7%w!sSEx2K!u%%x!sREy2K!s~%y!sREz3K3!$ij$z!sSE{3K3!s3%{!sSE|3K2!u%%|!sSE}3K2!s3%}!sSE~3K1!y\%~!sSD303K1!y]$30!sSE13K1!x-$31!sSE23K1!s3$32!sSE32K!t#%3!sR=i343HK'pB2134i354Hlen!s[$5i366Hopw17!s6$6i374Hopw!s4$7i383H!#:+$38i392H!sM%9i3:3Hw!ts%:i3;2HK!s2$;i3<4regs!s4$<i3=3!t9'=i3>3!t$'>i3?1m!s1$?o").
Qed.

(* [comment removed for export] *)
Lemma blk_W3h : forall m opw len regs,
  KR regs -> getr regs 7 = zw opw -> getr regs 26 = zw len -> 0 < opw <= x_wnext X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x3e0)) : word) m s6p_rom)
              (mkst R (if opw <? len then ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x418)) : word)) m s6p_rom)
   /\ KR R /\ getr R 1 = zw (WB + (x_wnext X - opw)) /\ (opw < len -> getr R 25 = zw opw)
   /\ (forall r, reg_in r [1; 21; 25]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Ifw4p ()) [] "#+2Ap%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Ag006bS1Bp,1sO1g008>S1C!s4+9[S1Dp,3LFXp,3DFXp,1Sg00:i!sI%O4S1EQ!sI8<E!sI,Ff0O<S1Gg00=bS1HQ!uy$><S1If1g00?>S1JQ1>g00?aS1KQ1<!s%$!ud&LO1S1Mg00@?S1Ng00@[S1OQ1>Q1MO2dO3O2g00A>S1Pf3O1O3Q!t1$Q1If2Q!t#$Q1K!v]$<!s+'!t$&QO1S1R!s2%SQ1NQ!s}&S!s}&Q!sx'g00BCS1Tg00B^S1Ug00C:S1Vf5O2S1Wg011IS1Xf5g00KEQ1AO1S1YO2O2Q1Uf6g00CXS1Z!tV'!tM&[Q!ub&!yA$\O1S1]O2S1^O2S1_Q1TQ1XQ1Vf6O2Q1_O2f5Q!xTBQ1AQ!x<'Q!x7'Q1EQ1Ff6O<!sy$!v:'7!v:'[Q1NO3S1`!ug$!t-$!vd%!sS7!u7%!z?$aO1!s`&b!s`'ZP!s`C!w9$c!s`+d!s`&1S!s_@<Q!xt%e!s_+f!s_$g00D5S1g!u}$g00DR!wB$O2O1S1h!sw>6!so+i!so$Q!sj$P0g00Ei!sj-j!uDAaO1S1k!sr+l!sr3G?!sr-m!uWA2!uZ&nO1!sw+o!u\'HU!so%1S1p!taAe!se-q!se'Im!se+r!tTAeO1S1sO1S1t!sk&u!uK&YO1S1v!sd>!{+$w!s\&x!y%'WB!xHC4O1S1y!u'+z!t>&EO1S1{!ucAyO1S1|!sa+}!sa&FO1S1~!saA<!{+%20O1S2!vQ+22!vQ'L]S23g00M;S24g00NCS25g00NoS26!}y$!|x+O3Q!s9&!xW$27!uf@!t@%8!t@+9!u'%23Q24Q25!sq'!}u+!t+3:!vlAyO1S2;!t++<!zQ,1S!ur'2!ux'!s%2R!#:&$!s$2!tD$=!vlAcO1S2>!tD+?!tD'!{r%WBg00OMg00P_S2@Q1Y!s^$!uI&O2!s4/S2A!t9>=!t1+B!vU&!v9&1S2C!s^>Q!s^+D!ti&KQ!|x%S2EO3!uN<!}C-2F!s`&[O1S2GO3O2!s$Cg00Q<S2HQ1?!s%$Tg00QVS2Ig00RZS2Jg00SbS2Kp,2fxf9!tJ$9!wl7!s//!s>+2Q2;O1S2L!wo%S2M!s/'N!x11S2O!u:&Pf<g00TdS2QO5Q!tG'0g00Z7S2R!#=0$ZWS2Sf;f:O2!t`7!tZ'!t45T!t4&U!s]=!s2-!t}'!sl3V!sl&Wn010!s#$20000f<Q2QO5!xS&G!xY00!w|-3!ww+XO2S2Y!#78'WBQ!z:$f;!wd$!#4D&U!u`'!ss'1!|_1c!td%Z!s{&[O2S2\Q1Pf<O1O3!#C>$Q10Q1>O1S2]Q1HQ2Rg01V5S2^!vy$_GS2_Q2]Q2XQ!s/%!t/0aO1S2`!u++a!sJ&2[g00_gS2bQ2]O1S2cO3O3O3S2dO2g01ZSS2eO3S2f!u1,2f1O2S2gQ1If;f1O2!to'i201rpB1120!z['i211RpB0121O2f6!sk,9Q!#>I?:Q!#>-?:Q!#=k>:Q!#=P$h!s>5iO2Q!#<^3:Q!#<C$m!s>5oO2Q!#;S3:Q!#;;$r!s>5uO2Q!#:^3:Q!#:H?:Q!#:,${!s>5}O2Q!#9Z3:Q22O2Q!#8P3:Q29O2Q!#7b3:Q2<O2Q!#6\3:Q2?O2Q!#5a3:Q2BO2Q!#5A3:Q2DO2Q!#4y0:Q2FO2Q!#4YH!su0;!xQA;!xQ@;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQA;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ7;!xQMQ!#9},Q2IQ2J!#8M'=Q2Pf@Q!#8a0Q2RQ1:Q2Sf?f>O2Q2UQ!#783@!#789!#6s6?!tU$!#6s+!s|%!sV&\Q1Pf@!#6N,2]Q!#5-'!#4}$?!#4}-!#4x0!#4s'0!v8,=!{%A>!{%@>!{%:>!{%:>!{%:>!{%:>!{%:>!{%:>!{%A>!{%:>!{%:>!{%:>!{%:>!{%:>!{%:>!{%:>!{%7>!{%N!ss/?!x0@?!x0:?!x0:?!x0:?!x0:?!x0:?!x0:?!x0A?!x0:?!x0:?!x0:?!x0:?!x0:?!x0:?!x0:?!x07?!x0K!#41=AQ2PfD!#41;CfB!#419D!#41MC!tU$!#41+!s|%!sV&\Q1PfD!#41?C!#B<$h!#44LA!zc@B!zc:B!zc:B!zc:B!zc:B!zc:B!zc:B!zcAB!zc:B!zc:B!zc:B!zc:B!zc:B!zc:B!zc:B!zc7B!zcL!sq/C!wh:C!wh:C!wh:C!wh:C!wh:C!wh:C!whAC!wh:C!wh:C!wh:C!wh:C!wh:C!wh:C!wh:C!wh7C!whI!#3K=EQ2PfH!#3K;GfF!#3K9H!#3KMG!tU$!#3K+!s|%!sV&\Q1PfH!#3K?G!#@VPE!z@:F!z@:F!z@:F!z@:F!z@:F!z@:F!z@AF!z@:F!z@:F!z@:F!z@:F!z@:F!z@:F!z@:F!z@7F!z@J!so/G!wN:G!wN:G!wN:G!wN:G!wN:G!wNAG!wN:G!wN:G!wN:G!wN:G!wN:G!wN:G!wN:G!wN7G!wNG!~f>IQ2PfL!~f<KfJ!~f:L!~fNK!tU$!~f,!s|%!sV&!~f$L!~f@K!~fQI!y~:J!y~:J!y~:J!y~:J!y~:J!y~AJ!y~:J!y~:J!y~:J!y~:J!y~:J!y~:J!y~:J!y~7J!y~H!sm/K!w4:K!w4:K!w4:K!w4:K!w4AK!w4:K!w4:K!w4:K!w4:K!w4:K!w4:K!w4:K!w47K!w4E!~2>MQ2PfP!~2<OfN!~2:P!~2NO!tU$!~2,!s|%!sV&!~2$P!~2@O!~2QM!yd:N!yd:N!yd:N!yd:N!ydAN!yd:N!yd:N!yd:N!yd:N!yd:N!yd:N!yd:N!yd7N!ydF!sk/O!vr:O!vr:O!vr:O!vrAO!vr:O!vr:O!vr:O!vr:O!vr:O!vr:O!vr:O!vr7O!vrC!}V>QQ2PfT!}V<SfR!}V:T!}VNS!tU$!}V,!s|%!sV&!}V$T!}V@S!}VQQ!yJ:R!yJ:R!yJ:R!yJAR!yJ:R!yJ:R!yJ:R!yJ:R!yJ:R!yJ:R!yJ:R!yJ7R!yJD!si/S!vX:S!vX:S!vXAS!vX:S!vX:S!vX:S!vX:S!vX:S!vX:S!vX:S!vX7S!vXA!|z>UQ2PfX!|z<WfV!|z:X!|zNW!tU$!|z,!s|%!sV&!|z$X!|z@W!|zQU!y0:V!y0:V!y0AV!y0:V!y0:V!y0:V!y0:V!y0:V!y0:V!y0:V!y07V!y0B!sg/W!v>:W!v>AW!v>:W!v>:W!v>:W!v>:W!v>:W!v>:W!v>:W!v>7W!v>?!|F>YQ2Pf\!|F<[fZ!|F:\!|FN[!tU$!|F,!s|%!sV&!|F$\!|F@[!|FQY!xn:Z!xnAZ!xn:Z!xn:Z!xn:Z!xn:Z!xn:Z!xn:Z!xn:Z!xn7Z!xn@!se/[!u|A[!u|:[!u|:[!u|:[!u|:[!u|:[!u|:[!u|:[!u|7[!u|=!{j>]Q2Pf`!{j<_f^!{j:`!{jN_O!{j1!s|%!sV&!{j$`!{j@_!{jQ]!xTA^!xT:^!xT:^!xT:^!xT:^!xT:^!xT:^!xT:^!xT7^!xT>!sc/_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[7_!u[;!{/>aQ2Pfd!{/<cfb!{/:d!{/NcO!{/1!s|%!sV&!{/$d!{/@c!{/Qa!x3:b!x3:b!x3:b!x3:b!x3:b!x3:b!x3:b!x37b!x3<!sa/c!uA:c!uA:c!uA:c!uA:c!uA:c!uA:c!uA7c!uA9!zL>eQ2Pfh!zL<gff!zL:h!zLNg!zL2!s|%!sV&!zL$h!zL@g!zLQe!wq:f!wq:f!wq:f!wq:f!wq:f!wq:f!wq7f!wq:!s_/g!u#:g!u#:g!u#:g!u#:g!u#:g!u#7g!u#7!yp>iQ2Pfl!yp<kfj!yp:l!ypNk!yp2!s|%!sV&!yp$l!yp@k!ypQi!wW:j!wW:j!wW:j!wW:j!wW:j!wW7j!wW8!s]/k!te:k!te:k!te:k!te:k!te7k!te5!y<>mQ2Pfp!y<<ofn!y<:p!y<No!y<2!s|%!y</p!y<@o!y<Qm!w=:n!w=:n!w=:n!w=:n!w=7n!w=6!s[/o!tK:o!tK:o!tK:o!tK7o!tK3!x`>qQ2Pft!x`<sfr!x`:t!x`Ns!x`2!s|%!x`/t!x`@s!x`Qq!v{:r!v{:r!v{:r!v{7r!v{4!sY/s!t1:s!t1:s!t17s!t11!x+>uQ2Pfx!x+<wfv!x+:x!x+Nw!x+2!s|%!x+/x!x+@w!x+Qu!va:v!va:v!va7v!va2!sW/w!so:w!so7w!so/!wP>yQ2Pf|!wP<{fz!wP:|!wPN{!wP2!s|%!wP/|!wP@{!wPQy!vG:z!vG7z!vG0!sU/{!sU7{!sU,!vt>}Q2Pp+01A!vw;p+01@f~!vz9!s`,!v}H!sr$!w$1!t,,!w'-!s}$!w-?!s\%!w1P}!vB7~!vB,g01`Xp+01B!tL%2g01a:S2i!ts&!s='Q1!sL$A!s:$O2!v@&!sD'O3!s7&C!sF&S2jQ2RQ!sm+D!sC$!sm+!sM$D!{^?p+01E!wk&!$A%8f!wa<!$@}Jg00W]S2k!$t6$p+01G!wl5Gp+01F!wo5H!woC!$A?F1!t3&E!v-&g00[4S2lg00[US2mg00\^S2nQ2J!sy$g00]eS2o!sU$g00^jS2pQ1;Q2_Q1;!tx$!s1,E!s1%Q!uW'!s@&!us%bQ1;O1!$k6$qO3O3g00`GS2r!s0$aOS2sg00bSS2tO4S2uO3S2vg00cXS2wQ2eg01a^S2xg00f3S2yg00g<S2zQ!s%~zg00g[S2{!$np$|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LQ2yQ2zQ!s4%MO1S3NO4S3OQ2bQ2mO1f0Q1Ug00iCS3PQ2uQ3LO2S3QQ!s4&NO2S3RO2eQ!xk,!s?$OO4eg00jHQ2mQ2vO2S3SO6g00jiS3T!sQ/2_Q2mQ!tA,O3S3UO4S3VeQ3Vg00l1S3W!sm$!t1'HQ!yq%EQ!yl2G!yw0!yF$Q2rO3Q2sQ!y7$3XO3S3YQ3Uf0O4Q!tX+HQ3XQ!tE%ZeQ3Zg00m@S3[!#4:'!sy%!$s6%MQ1NO3O2S3!|t0!#8C-!sV0S!sV+]!sV&G!u^%^!sY6uO2S3_Q1P!{w+!sR%`!sR6xO2S3a!#f0-S3bg00m[S3cO2S3dO2S3eO2!}?$Q3[Q3^Q3ep+01C!s4$`Q3df[!s1$bQ3cfWQ1NO4!s$%!t>,!u]$!xa$o!vy&!w=1H!wH0!w=7f!yO$!vC1!v'$Q3PQ3f!y_$!sD2_!sD,!zc&!z^$gO1S3h!sT4a!sT4!sO$iO1S3j!sT&3c!#5/&S3keQ3keg00n7Q3f!uL&_g00o@S3l!%=N$o`S3mO2S3ng010iS3oQ1;Q3mQ1MQ3LO4Q2_Q3nQ!s=,SQ3N!s=6tQ3h!s=6wQ3jO4Q2bQ3n!#59$O3O3S3pO3S3qeS3rQ3qQ3[!u\$XQ1Vp+01IO2S3s!#75%IQ1^O2S3t!#?W%!sN-HO2S3u!sN&H!sN&!}=$w!sQ/!yz,2S3xQ1U!#7++1ZQ1[Q1tO2S3yO2S3zO2S3{!t70!z4$2S3|Q1U!#7W$!s\&!$|@$sO1S3}O1S3~O2S40O2S41O2S42!wR$S43O2S44O2!z?$sQ3tg011eS45Q1[Q!s[%6Q1UQ1VQ1[O2S47!u,&3~O2!s?&40O2!#:['000S48!sK&!sY%9Q3cg012MS4:!s}%f1O3pB0000i222HapB0122S4;Q!sS$!sd&!s~0!sF$<Q!tg%1KQ17O1S4=O2S4>Q!td+4=!td+!u~%!sH%?O2S4@!tr1A!t:&!tb%4=!tb,!t\'B!t\1!sk$C!t_1D!t_']O2S4E!tW,1]!tW,^!v=3F!tI01]!tI5G!tI0!sh0!sF$H!v#-8O1S4IO2S4J!v#-I!v#3!sH$K!tY3L!u|1I!tY5M!u|1K!tY3N!tY'tO2S4O!uy-t!tQ+3y!tF3P!uy1t!tF5Q!tF0!sh0!sF$R!tF'!%8+&2S4S!tL-!s=+!u}0!sT/T!tc3U!tc1!sQ&!ti5V!v11T!ti3W!ti'B!t;,X!ti-B!ti9!sT-Y!ti3Z!ti1B!ti;[!ti1Y!ti3\!ti%g0131S4]!t@,^!yR-]!tn8!sT/_!tn3`!y^1]!tn;a!tn1_!tn3bp-0Q1;Q2bg014JS4cO1g0156S4dQ!s3'VS4eQ1;f!tY$fg0164S4gQ1;!sE$6RS4hg0176S4i!s;'7aS4jg018@S4kQ4kg018`S4lg019@S4mQ!sQ&Q4jQ!sG$Q!sB%dS4n!sB::HS4oQ1;g01;3S4pQ1;Q1VO2S4qg01;VS4rg01<=S4s!sA$3O2S4tO4g01<`S4uO7g01=@S4v!t/7f3O6S4w!sK%dS4xQ4kO1Q!t\9Q!tW$Q!tG$>FS4yQ4tO4Q4uO7S4zO8g01>!uY-lO2S4{g01?Of0f2g01@AS4|Q2Rg00daS4}O2S4~Q!%7#&@[f0f2O2Q4}O3dg01AG!uc%f1O3O4S50i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y+$6i274__p!s4%7!xo&1T!z;%f0O2f!zI$X!t?%2S51!yJ-6!s+$7f0!#P?%Z!#<?,!s6$p+01TO3i287__arith!tR$8i297__sat65!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%70!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%8!tx%Hp+01BO4Q3[Q3wQ4!s/%uQ3vQ46Q48Q4;Q4<Q4>Q4AQ4BQ4DQ4EQ4FQ4GQ4HQ4JQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ4SQ4UQ4VQ4WQ4XQ4ZQ4[Q4\Q4^Q4`Q4aQ!~P-!~>$Q!~F&Q4fQ!~2&Q4h!{[9!}l8Q4zQ4wO7Q!|A+zO8Q4{Q5!u_%!w+%!vy%5!z?%!z74X!z7/!z,;Up+01Y!#=3$+0!#Z[$RO!t,%!w<%!w1%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!w[~!w[yw!#4iAtQ4rg01AfS52!s7$!#6N$[O2S53Q11Q1\O1O3!#5+&54!xP-54!xPRf1Q1Uf0!x&$O2Q1Uf1!#BC2!#3^-!#IH%Y!xW~!xW<!}H&{Q43!s/$xQ3zp,7Hwnext0!s0+1!sN%42Q3c!sN$|Q41p,3HW0!yA~!yA$!vq$!s%-2_Q4cg01cjS55g01dVS56!#;n$e?S57!sJ$|O2Q!s<$Q!s7&zQ2{O!|}$!s6%{O2S58!#\^$1ehS59O2!zM'O3Q!#>L+fTS5:!so$:!t3%g2S5;!y~$f5!s;%Q!s63!#>}$5O2S5<f5!sE'!#S{$f1Q!sv-!sW03O2f2!sT,!su24O2!sr1!s41!|GD!#=p@Q4yQ!#?/$21O2!{m&!#5:+!szc`!szu1\!szhg01gPS5=Q!#3+%!t&%yO2S5>O3Q4rQ!#37$!#3+$3}O1O3S5?!uDm5>!sr4!#4xCQ!tO+O8!s$'!#4P@i2I4__x!#fp$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x!s^%LQ!}42!#:Z$4O2S5@Q!s%%1UQ1gf3f4O2Q40!#B%'5!#5P$5!#Tn3!s+8!#5h&I!s+$J!s+$K!s+$Lf0!%j@,!%jR&!#Iy&g01h3!x5%iF!#Bw',2WBp,:Hdistbits0p,9Hlen!s2&6H!s/&3HW1p,4HWN0O!#6]$!#6o~!#6o&!#_h1!#>O%g01BIS5A!#_j%G!#_j2I!#_u/!#_j55BQ3KO2S5C!#Mp$5C!#9w'!#[V,5AQ5BQ3MO2S5D!sO&D!sO>gO2S5E!sO&EQ3y!sO;iO2S5F!sO&F!xd$O2!#_y-5GeQ5Geg01CNQ5BQ2_Q3lg01DXS5HQ1;O2S5IQ3oQ!s4$Q3KQ1^!#_<$!s=0M!s=9gQ3y!s=6iQ40!#_j$5IO1S5J!#_m'5!vJ$LeS5MQ5LQ1NQ3ceQ3ceg01E7!wL&H!wL3J!wW0!wL5Q5JO2S5NeS5OQ5NQ1Ng01FA!#hT%L!s}&I!s}3K!t00!s}62b!vK%GKS5PQ2RO2O1S5QO4S5ReS5SQ5Rg01HRS5Tp,2fxQ2Jg01I_S5UQ35Q2_Q2RQ2eQ2bQ2R!#4r$Vg01JkS5WQ3pQ5KQ5Q!uW2L!tn0!tc$S5XQ2r!td%Q2O!%au%2O!%w:&9Q2OO2dO3S5Yp+01MQ2Qg01L4S5Zg00h:S5[Q2TO1S5\!xo$mQ2yQ2{!#rs$3mg01jaQ3jg01kjQ4=g01m3Q3h!#nU$5]!y_%^!sa-|O1S5_!s7-}O1S5`!s7-~O1S5a!s7,30O1S5b!s7-1O1S5c!s7&3L!s/'j!sI-4O1S5d!s7-5O1S5e!s7-6O1S5f!s7-7O1S5g!s7-8O1S5h!s7-9O1S5i!s7-:O1S5!tE/;O1S5k!s7-<O1S5l!s7-=O1S5m!s7->O1S5n!s7-?O1S5o!s7%g02<eg02=nQ4=Q5]O2!#cI$5p!sW-AO1S5q!s7-BO1S5r!s7-CO1S5s!s7&!vO,N!sI-F!xA'!s4$G!s40H!s40I!s4+3h!{N$m!#jK+!z2%t!s5/!s$KS5u!#[,$M>S5vO1Q2zQ3iO1S5wQ!#3+2K!%ix3!s%88!%i~6O1S5xO1S5!#4,6MQ!s=8g!t>I!s%'5x!tG9!tM'zO1!#5Q7!t3P!s%Y5zO1S5{!tn?!s$ES5|!u872{!u8&!sE$1S5}!sJ6!#IO$Q!sB8|!s=9}!s=9~!s=830!s=9!tA932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=%!#?v+!s$cS5~Q2bQ5PO1!#>k$Q5PQ5PO2O1S60!sA2!s%&mQ1;O2Q5HO2Q3m!sQ%1O9S62Q3UQ4|!#?Y$NES63Q4d!$'C$2S64Q3oQ!s9,Q!sU$O4S65O2Q1HQ64g01OOS66Q2JQ!#?g$4}Q5VQ5Wg01PQQ2O!#?Z$g01Q^Q1;Q5XO2Q5QO5S67!$+V'8Q65O3dQ4~g01R>S68Q10f0O1Q10f1O1Q1!#~\$0f2O1f1f0!$8i%;g01R\S69f3f2O2Q!s/$1O2O3S6:!#K8$!sN%Q69!%w0$!s/%0O2!sh&0f3O1!sA$!$5M%S6;Q6:!sB&4O1!t$$!sB&g01SFf2!tO%f0n20!$7o&12!s-%0i2M2b!#N:$Mi2N2b!#h[$Ni2O1n!s1$OS6<Q!uW46;pB112M!s+$N!s+$OS6=f0Q19Q2PQ1PQ2OO1S6>Q4|Q1;Q2O!wI%!uR$!sK%!uT$Q19Q6>O2O3dO4i2P1HpB212PS6?f4f3!u4&L!$:e-g01SjS6@!#F1%K!#F12MQ!#DW-!#KV56Ag01U0S6BQ6!yq$C!wh%TQ!%|k&Q!%|f$1W=S6Dg01XFQ3pg01YOO2S6EQ6CO2O2Q2eO3S6FQ!$:61M!xB'G!#PT,0!u0%[3S6H!#HC%NQ6AQ62O4!$=/4KQ!#E}$NQ2!z:$I!$=2,!$,E$!u;$\8S6J!u;&KO2O1g01];S6LQ6A!se$g01^CS6M!sJ&NO3!$=P%!$;m0!$>d/!vx+L!vx3N!w'0!vx7OQ!vk0!v:5N!v:'P!v:2Q!v5+OQ6O!v5:L!$@>%O!v5&Q!v55OQ!v$%Q6LQ6O!sv&!un9!$AR@M!t:&!%D,$S6R!$AU-U!s@,!$EwE!$A7-!%DP1!s9$!v7$O!$A73!%DY?!s_$!$A7:S6SO!$F'/!xG1N!xG3P!s1,O!xG9T!xGCP!xG'U!xG<QQ6T!xG:N!w3&Q!w3&V!xG5T!xG/T!sv&!xG3!u]0O!u]3Q!uh0!u]7WQ6Cf1!u]51I!#7P$!uc&Q!uc'X!uc<RQ6W!uc:O!uc&R!uc&Y!uc+1!uc'W!uc/W!sv&!uc1!z|AQ!t2&!%AS$S6Z!z|4T!z|WS!z|5S!tl$!z|5T!z|C!%B&;S6[!z|0!x?+Q!x?3S!s1,R!x?9\Q6Cf3!x?86!x?-T!x?']!x?<U!tS&R!tS3T!t^0!tS7^!xw:R!wk&U!wk&_!wk+4!xw'^!xw/^!sS%!xw3!uQ57!uQ-U!uQ'`!uQ<V!uQ&S!uQ3U!u\0!uQ7a!uQ:S!uQ&V!uQ&b!uQ+5!uQ'a!uQ/a!sS%!uQ0!{HAU!t0&!%?y$S6c!{H4X!{HWW!{H5!}6$V!{H5X!{HCWf1O2S6d!{K9e!{K0!x029!#D+$dO3S6f!x#<Y!x#&V!x#3X!s1,W!x#9g!x#:V!vu&Y!vu&h!vu+8!x#'g!x#/g!sS%!x#1!tr/Z!tr&W!tr3Y!t}0!tr7i!tr:W!tr&Z!tr&j!tr+9!tr'i!tr/i!sS%!tr-!yqAY!t-&!%=L$S6k!yq4\!yqW[!yq5[!th$!yq5\!yqC!%={;S6l!#6;0!wN'\!wN&Y!wN3[!s1,Z!wN9m!wN:Z!vF&]!vF&n!vF+<Q!$N5-Z!tA3\!tL0!tA7o!x-/!sk$]!x-1!tZ3[!tZ&^!tZ&p!tZ+=Q1P!#fY$6q!sH,O3S6rf0i2Q1x!vM$Q!sz&!s`3!u<+[!u<3]!uG0!u<7sQ5\!u<+s!tK&bQ5vO1O3S6t!uD<\!uD&_!uD&u!tb+>Q!u<%!s@%!xp'ef0O1Q6rQ6<Q!#NE'UQ6q!#N=&T!#N=2U!#N=+q!#N=%!#N8$!#42&!#j_$T!#j_,TO2dO3Q6qO3g01_GS6vQ1:Q6q!zX$!u93^!u9&a!u9&w!u9+@f0!s?,O3i2R1b!wI$RS6xf1Q2Uf0O6!sx5]!sx&!%?/$S6y!sx+?!}M&!%?I&g01_eS6z!~B>_!ss&b!ss&{!~B4b!~BWaO2S6|O2S6}O1S6~!~K/a!tq$O2S70!~N3b!~NCaf1O2S71!~Q87!#LA'f@Q3[!{/'!w8-!uI&a!uI/!&fG\@O<S73!v0,1If@Q2XO2!v7>!un$4!#5V2`!wQ$!#5V'1IfAQ2[!so$!vl%!v591IfB!#@q,`!#5c8S75O2S76f0Q3[Q73Q75g01n<S77!uq[p+01^f@Q2dQ4~p+01Wf8OAg01oNS78!v&+!&Ub2!&lE&!&\S&dO3Q2]eS79O2S7:!#3m/^!#3m2`!s1,_!#3m77;g01olS7<Q5uQ79!#9]$!wR-g0211S7=Q74Q4!&G,%S7>f<Q79O1S7?Q4|Q1:Q7>O2S7@O!&T9&7!s9$3S7AQ!uS+A!uS&2Z!uN,2Z!uI-BO2S7C!uI0_!uI3a!uT0!#yL5!uA&B!uA+!x|&f=Q7BO1!t~&!y;,2!u&,C!yR/Q!$d7,fB!zb$S7D!ze>bO2S7EO2S7FO1S7G!zk/b!s}%2S7H!s{,C!zn/c!zn,S7I!zq3D!zq-b!zq5S7JO2Q!#6R$!to-7=Q7E!$Y<$7KO2S7LO1!sI$HQ1:!#R}$!uB:cO2S7M!}%%!#6^$g021QS7NQ1;!t4'PQ7LQ7F!#8v%1!#be'PO2S7Og021nS7P!tQ'g01`?!#9?%4?Q1VO3S7QO1S7R!s<&7MQ1gg022OS7SQ4?g022lS7TQ7M!z:&!uH$!s3%S7U!u|,g023IS7V!sC'Q4@!wB$XQ1VQ7=!uT3dO2S7W!sm&XO2Q1UQ7X!t2&!sx+40S7YQ!sN&Q1U!u+&2S7Z!xG%Q4?!t'6eO2S7[!t'&\O2Q1XQ7\!s`$!t'/WS7]Q!sN&Q7Q!uy'T!su3fO2S7^!su&_!vU$!sk+5=S7`Q!sD&!sk-!tb4gO2S7a!sk&bQ7a!#5q'7TQ!s?&!s`9hO2!sD+!$@c~!$@c5!$@l225cS7c!$@Q$g026OS7d!s1%78!sM$!&n#&S7e!$@a%32O2S7fO3Q58O3Q55!sd+7Y!s-%8B!t3$KQ5!$AA%8O3S7g!$A_/34!$Ap133O2S7h!s4'!}E$O3O3Q59!zd$!u#$Q!tz'Q7f!tM1Q!t-35!t-+!uH$Q7eQ7hO3!se-!$C#$}!t7'!t9-!$B}&!$C#+!$B&5!$Bq08!$At%7O2O4f4!sD'<f8!$B%/2!s]4!$B}48O2!s\/!sh1!$C_-!sj&3!sz:!st%6!st1!$8^%!$CKB!$?LY!$@S017O1O3S7i!$?_3m!$Bqa2!zT+j!t&+!sc?7jQ4rQ!tW+O7O8!$B0C!s=8g028k!u3U7ig029OS7kQ4q!tS'6!$BgGg02:!zq$!uq&<!uq+l!s9'4O2S7mO3S7nQ7kQ5=!s]&Y!tI%!$GB&LO2O3Q7j!$Q4'!u{F!woZrQ7m!w_ImQ4yQ7l!w_+!$J%l>!$J}u8!szi7l!|94sO!$Ul+!$L%lk!t~6!sc?!$Ke'7jO3!yb+!s7$n!yM-!s$/!$WWEI!s+$J!s+$K!s+$Li2S4__x!sF%Si2T4__x7!s4$Ti2U4__x8!s4$US7!th$!s%8!#?x,f!$XO%2!#?X/Q7Qg02;<!#A|&H!x4$@f4!$JT$gQ7SQ4?f9O2f3!#A0+!s{$WQ1Xf5f4O!t#$!t1$9O2S7pQ7pQ1Uf7Q3y!s@+!&x}&;Q1gf7f8!t'$f7Q2@f9f:O2!#E2/!s+G!$Km=!s+$S!s+$T!s+$US7qf0fB!$L+=p+02:!#?j'fAp,2WBfFfGp+024!$L0=!$Z5&!$L:'O!$KU$!$L,~B212Hi2V2r!ym%Vi2W1q!s1$Wi2X2H!y~%Xi2Y2H!$hL$Yi2Z2H!$hi$Zi2[2H!sa%[!s+$PO8Q7Df1O6Q3[Q7IQ7JQ7Hf1i2\2_H!y}$\!#J;$f<f1g02;YS7rf1Q2d!#Ph$f0O5O2i2]2Hr!sU$]!s+$VO4O4i2^3A2!$iH$^i2_2A!tU%_!#<X$i2`3Hms!s9$`!t\%i2a4__rc!s4$!$~r$`i2b4Hinv!s4$bf1f0O2n211100001012!s/$0!$t-$Pi2c3Hf!tY%c!sSEd2H!&}n$d!sRC!s+$1!sL'0!sL-12Q000i2e1e!u-$ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!uy%ii2j4Hsc!we%ji2k3Hs!v$%ki2l3Hol!tR$l!$-\$Xp!%AA&EO2Q2l!%7j$Q2wQ4}Q2xQ3LQ3NO4S7sQ!%8v,XQ3RQ3Q!%8[47sO4eQ3SO6Q!%8I6!sl,O3S7tO4S7ueQ7uQ!%8D$3YQ7t!%7T5!sP%veQ7vQ!%09$!$OP$!$NW$5SQ5RQ!$MD+Q!$M?-4}!$M?,7wQ!$M:3!$Lu1!$L[+Q5ZQ5[Q2VO1S7xQ!$Fd'!$LQ+Q!$L,'!$K}'!$Ku'!$Km'!$Ke'!$K]=!$KU'!$KM'!$KE'!$K='!$K5'!$K,'!$J}'!$Ju'!$Jm'!$Je'!$J]'!$JU&Q!$J>'!$J6'!$J-'!$I~'2yQ3DO1Q!$H}Y7y!#fr&Q5wQ!$:l,!$:\,61O9S7zQ7tQ4|Q!$:#3!s@$O4S7{!#8F$64Q!$9z1!x:%!$9Z/7{!$9Z$Q!$5a<Q6@Q6AQ6BQ7zO1S7|!$4w7Q6DQ6EQ7|O!$4c'7}Q!$4L3Q!$4G07z!#mI'!$4,7Q6J!tD&~!#jA'!$3{$Q6M!s@%80O!$3vH6OQ!u207}Q!$3#B!tm/!$2e7!te-!$2e%!t]:!#sR5!$2K0Wp!$2K-!$0i:6T!u:5!$/rA!u:/!$/X7!u:-!$/X%!u:4!tL'WQ7|!$-x,7}Q!$-[B!tL/!$-A7!tL-!$-A%!tL2!vX7Z!vX4!$-#'!$+E46\Q7|!$'e,7}Q!$'H?6^!u+0!$&N7!u+-!$&N%!u+3!t:,!$&1>6a!t:0!$%77!t:-!$%7%!t:0!v>7c!v>4!$$u'!$#847}Q!#~|?6g!tr0!#~&7!tr-!#~&%!tr1!#~&06i!sx0!#}07!sx-!#}0%!sx-!uj7k!uj4!#|n'!#{4<6m!tX0!#z:46o!tX/!#yZ%!tX0!s`%!#y@2VO1S81p!#y@-82f!#@_$!#y;=6sQ7x!t=%!#xF1!#x+/!t$%!#x+682!#x+/WQ81!#x+&!$,s&!#x+'W!#x+'81!#x+=V!#x+,V!#l2$81O3!#hS%81Q!#w6$W!#w6,!#vt0!wS$!&7?'!#vo4!#vU0!sT$!#vU'!#tdF!sX$!#td'!#r%/Q!#q|e!'FR02aQ!'Ey$S83!#r=-!#oc%!#q^'7;Q7<Q7y!#py+7>Q7?Q7@O6Q7A!#n2/A!#n2$84Q!#xZ&70!#nP/!#mS+!#xR,S85!#xU0hQ!#xI2S86!#mD96|!#QI%S87!#mA07G!#lw&Q!#lr187Q6}Q7OQ7P!sf'Q!#lA+E!#Qp'Q7T!#ly&O2Q7K!#Qz,7V!s@'!#l#0U!#k>$7U!#S/1Y!#lV'!#kQ/X!#k3%X!#k3/Q7]!#l3'!#k--!#kB&!#jp+Q7`!#kX5=!#k#+^!sP,_!sB$bQ!#j5~!#j5%7oQ!#S;G9!#S;:3!#S;~!#S;Z!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#Rp+84f0!#Rp$85Q86Q7!%00kg02?7!#o[2nO2S88!y5&!zI$88O2Q4C!#sX:20O!#Zk0!y=&!%7P@1!%7S4!#k{<2!#kD52!%/C12!#l-2!s@/!st>!sz&f!ss;!t#1O!%/~a!#gB'\O1O2S89Q4r!#jK,|!s<%:!#b?f8:Q4yQ89!sr4!%I684O6!#a]O!%:<';Q1Uf0!#}:$X!$^}$f4!xx/!#^e37f!#7r,T!#7r,24O1O3!}m%+024fBf^O!#ZQ$!#]_~!#]_%m!%E7%!#[^$mi2n2Hc!ub$n!#\d%;f1Q7rf1Q83!#\_-!sJ$!#\Y,!sf$!#\F%!s2$!#\?%!s+$!#\7%!s+$b!#[-Gc!sLH!#[zc!tl$!#[{$!%M-$g!s+$!%KE$i!s+$j!s+$k!sp$lf0O1n200212R!sq%2!sz$!s'$i2o2b!sy%o!s+$R!$D%@A!$8e%!'D8:j!%ui:!'D5Mp!%wP$!$5b2!%x$&!s_'!$8j&D!$8jBC!$D::!#H%+ei2p3K2!#jA$pi2q2K!|R%q!wN+0!wt9i2r2K!}+%r!wz7!sR1s3K2!%6m$s!#bEDt3K19!s3$t!sSEu3K2!#A3$u!tUEv3K2!ur%v!sSEw3K1!v7%w!sSEx2K!u%%x!sREy2K!s~%y!sREz3K3!$kB$z!sSE{3K3!s3%{!sSE|3K2!u%%|!sSE}3K2!s3%}!sSE~3K1!y\%~!sSD303K1!y]$30!sSE13K1!x-$31!sSE23K1!s3$32!sSE32K!t#%3!sR=i343HK'pB2134i354Hlen!s[$5i366Hopw17!s6$6i374Hopw!s4$7i383H!#:;$38i392H!sM%9i3:2HK!s2$:i3;4regs!s4$;i3<3!t+'<i3=3!ss'=i3>1m!s1$>o").
Qed.

(* [comment removed for export] *)
Lemma blk_W2h : forall SV m ob opw len regs,
  KR regs -> MEMI SV m ob -> In (0, 8%nat, x_wsize X + x_wnext X) SV ->
  getr regs 7 = zw opw -> getr regs 26 = zw len ->
  0 < x_wnext X < opw -> opw <= x_wsize X + x_wnext X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 ->
  let opw' := opw - x_wnext X in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2dc)) : word) m s6p_rom)
              (mkst R (if opw' <? len then ((waddr! (AddrP.f_inflate_fast + 0x2fc)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x418)) : word)) m s6p_rom)
   /\ KR R /\ getr R 1 = zw (WB + (x_wsize X + x_wnext X - opw)) /\ getr R 7 = zw opw' /\ (opw' < len -> getr R 25 = zw opw')
   /\ (forall r, reg_in r [1; 7; 21; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob opw len regs HK HM Hslot H7 H26 Hw Hopw Hopw17 Hlen opw'. subst opw'.
  pose proof (fcells_get DPImg.psegs sp m SV _ _ _ (MEMI_saved SV m ob HM) Hslot) as Hc0. rewrite Z.add_0_r in Hc0. unfold cell in Hc0.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  pose proof Hmap_sp as Wsp. unfold mapped in Wsp. clear_layout. clear HM. cbn [x_wnext x_wsize ffx_of] in *.
  destruct (Z.ltb_spec (opw - is_wnext s) len) as [Hol|Hol].
  - symex DPImg.psegs fastC6p 12%nat [false] [RVal (EAdd (EVar 34%nat) (EVar 35%nat))]
      [(7, EVar 32%nat); (26, EVar 33%nat); (29, EVar 34%nat); (31, EVar 35%nat); (8, EVar 36%nat); (2, EVar 37%nat)]
      [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
      [opw; len; is_wsize s; is_wnext s; WB; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2dc)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [brc | mlia | idtac "LEFT_W2a" G] end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (1%bv : reg) as A1. symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25.
    split; [rewrite A1; f_equal; rewrite ?szwrap32_small by lia; mlia|].
    split; [rewrite A7; f_equal; brc|].
    split; [intros _; rewrite A25; f_equal; brc | fr_weak Hfr].
  - symex DPImg.psegs fastC6p 12%nat [true] [RVal (EAdd (EVar 34%nat) (EVar 35%nat))]
      [(7, EVar 32%nat); (26, EVar 33%nat); (29, EVar 34%nat); (31, EVar 35%nat); (8, EVar 36%nat); (2, EVar 37%nat)]
      [(32%nat, 2^17); (33%nat, 2^17); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
      [opw; len; is_wsize s; is_wnext s; WB; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x2dc)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [brc | mlia | idtac "LEFT_W2b" G] end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (1%bv : reg) as A1. symex_reg HR (7%bv : reg) as A7.
    split; [rewrite A1; f_equal; rewrite ?szwrap32_small by lia; mlia|].
    split; [rewrite A7; f_equal; brc|].
    split; [intros Hc; lia | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma blk_W2m : forall m opw' len regs,
  KR regs -> getr regs 7 = zw opw' -> getr regs 26 = zw len -> 0 <= opw' <= len -> len < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x314)) : word) m s6p_rom)
              (mkst R (if x_wnext X <? len - opw' then ((waddr! (AddrP.f_inflate_fast + 0x320)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x478)) : word)) m s6p_rom)
   /\ KR R /\ getr R 26 = zw (len - opw') /\ (x_wnext X < len - opw' -> getr R 7 = zw WB)
   /\ (forall r, reg_in r [7; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Ifw4p ()) [] "#+T?p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Ag006bS1Bp,1sO1g008>S1C!s4+9[S1Dp,3LFXp,3DFXp,1Sg00:i!sI%O4S1EQ!sI8<E!sI,Ff0O<S1Gg00=bS1HQ!uy$><S1If1g00?>S1JQ1>g00?aS1KQ1<!s%$!ud&LO1S1Mg00@?S1Ng00@[S1OQ1>Q1MO2dO3S1PO2g00A>S1Qf3O1O3Q!t4$Q1If2Q!t&$Q1K!v`$<!s+'!t'&RO1S1S!s2%TQ1NQ!t$&T!t$&UO2Q!s{'g00BCS1Vg011IS1Wg00C:S1Xf5O2S1YQ1Wf5f4O2!t[$B^S1Zf5g00CXS1[!tN'!tE&\Q!u]&!y<$]O1S1^O2S1_O2S1`f4Q!x=BQ1AQ!w}'Q!wx'Q1EQ1Ff5O<Q1V!ux,6!ux'\Q1NO3S1a!uJ$!t-$!vJ%!sS7!t}%!z$$bO1!s`&c!s`'ZP!s`C!vw$d!s`+e!s`&!w2$!s_=<Q!x]%f!s_+g!s_$g00D5S1h!u}$g00DRQ1AO1O2O1S1i!sw>6!so+j!so$Q!sj$P0g00Ei!sj-k!uDAbO1S1l!sr+m!sr3G?!sr-n!uWA2!uZ&oO1!sw+p!u\'HU!so%1S1q!taAf!se-r!se'Im!se+s!tTAfO1S1tO1S1u!sk&v!sk'KE!sk$S1wO1S1x!sn>!z|$y!sf&z!y3'WB!xRC4O1S1{!u5+|!vm&EO1S1}!umA{O1S1~!sa'20!sa&FO1S2!zQB<!{6%22O1S23!si+4!un'L]S25g00M;S26g00NCS27g00NoS28!}q$!}&+O3Q!s9&!xa$29!uf@!t@%:!t@+;!u'%25Q26Q27!sq'!~#+!t+3<!vlA{O1S2=!t++>!z[,1S!ur'2!ux'!s%2S!#9u$!s$2!tD$?!vlAdO1S2@!tD+A!tD'!{|%WBg00OMg00P_S2BQ1w!s^$!uI&O2!s4/S2C!t9>!uO,D!vU&!v9&1S2E!s^>R!s^+F!ti&KQ!}&%S2GO3!uN<!}M-2H!s`&\O1S2IO3O2!s$Cg00Q<S2JQ1?!s%$Vg00QVS2Kg00RZS2Lg00SbS2Mp,2fxf8!tJ$9!wl-<!#3&&!s%5!s>$2=!wl'S2N!s1,O!x-/S2P!u7&Qf;g00TdS2RO5Q!tD'0g00Z7S2S!#<x$ZWS2TQ1wQ2Bf9f:O2S2UO2!th4!tk'!t:3V!t:&W!sX7!z3/!s2$!u',!sl1X!sl&Yn010!s#$20000f;Q2RO5!xV&G!x\00!x#'T!sb&ZO2S2[!y:$U!#41'Z!uP$!uG$!s_'1!s_'M!s_&\!#4i0S2]!#Bn$Q10Q1>O1S2^Q1HQ2Sg01V5S2_!va$_GS2`Q2^Q2\Q!s/&Zg00_gS2aQ2^!sp%bO3S2cO2g01ZSS2dO3S2e!tY,2f1O2S2fQ1If:f1O2O3!tI%i201rpB1120!yr'i211RpB0121O2f5!sk,8Q!#=j?9Q!#=O?9Q!#=4>9Q!#<q$i!s>5jO2Q!#<#39Q!#;d$n!s>5pO2Q!#:t39Q!#:\$s!s>5vO2Q!#9u39Q!#9_?9Q!#9D$!#9<29Q20O2Q!#8q39Q24O2Q!#7g39Q2;O2Q!#6y39Q2>O2Q!#5s39Q2AO2Q!#4x39Q2DO2Q!#4X39Q2FO2Q!#4809Q2HO2Q!#3pH!su0:!xQA:!xQ@:!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQA:!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQ7:!xQMQ!#9<,Q2KQ2L!#7g'<Q2Qf?Q!#7{0Q2SQ1:Q!#7q'=f>O2S2gO2Q2WQ!#6W3?!#6W9!#6?%g!#6?1!sm$!#5m&2^Q!#4s'!#4j$>!#4j-!#4e0!#4`'0!u},<!znA=!zn@=!zn:=!zn:=!zn:=!zn:=!zn:=!zn:=!znA=!zn:=!zn:=!zn:=!zn:=!zn:=!zn:=!zn:=!zn7=!znN!ss/>!x0@>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x0A>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x07>!x0K!#3v=@Q2QfC!#3vAAfBO2S2hO!#3v8C!#3v@h!#3v1!sm$!#3v<B!#An$i!#3yL@!zP@A!zP:A!zP:A!zP:A!zP:A!zP:A!zP:A!zPAA!zP:A!zP:A!zP:A!zP:A!zP:A!zP:A!zP:A!zP7A!zPL!sq/B!wh:B!wh:B!wh:B!wh:B!wh:B!wh:B!whAB!wh:B!wh:B!wh:B!wh:B!wh:B!wh:B!wh:B!wh7B!whI!#38=DQ2QfG!#38AEfFO2S2jO!#388G!#38@j!#381!sm$!#38<F!#@0PD!z,:E!z,:E!z,:E!z,:E!z,:E!z,:E!z,AE!z,:E!z,:E!z,:E!z,:E!z,:E!z,:E!z,:E!z,7E!z,J!so/F!wN:F!wN:F!wN:F!wN:F!wN:F!wNAF!wN:F!wN:F!wN:F!wN:F!wN:F!wN:F!wN:F!wN7F!wNG!~S>HQ2QfK!~SBIfJO2S2kO!~S9K!~SAk!~S2!sm$!~S=J!~SQH!yk:I!yk:I!yk:I!yk:I!yk:I!ykAI!yk:I!yk:I!yk:I!yk:I!yk:I!yk:I!yk:I!yk7I!ykH!sm/J!w4:J!w4:J!w4:J!w4:J!w4AJ!w4:J!w4:J!w4:J!w4:J!w4:J!w4:J!w4:J!w47J!w4E!}w>LQ2QfO!}wBMfNO2S2lO!}w9O!}wAl!}w2!sm$!}w=N!}wQL!yQ:M!yQ:M!yQ:M!yQ:M!yQAM!yQ:M!yQ:M!yQ:M!yQ:M!yQ:M!yQ:M!yQ:M!yQ7M!yQF!sk/N!vr:N!vr:N!vr:N!vrAN!vr:N!vr:N!vr:N!vr:N!vr:N!vr:N!vr:N!vr7N!vrC!}C>PQ2QfS!}CBQfRO2S2mO!}C9S!}CAm!}C2!sm$!}C=R!}CQP!y7:Q!y7:Q!y7:Q!y7AQ!y7:Q!y7:Q!y7:Q!y7:Q!y7:Q!y7:Q!y7:Q!y77Q!y7D!si/R!vX:R!vX:R!vXAR!vX:R!vX:R!vX:R!vX:R!vX:R!vX:R!vX:R!vX7R!vXA!|g>TQ2QfW!|gBUfVO2S2nO!|g9W!|gAn!|g2!sm$!|g=V!|gQT!xu:U!xu:U!xuAU!xu:U!xu:U!xu:U!xu:U!xu:U!xu:U!xu:U!xu7U!xuB!sg/V!v>:V!v>AV!v>:V!v>:V!v>:V!v>:V!v>:V!v>:V!v>:V!v>7V!v>?!|3>XQ2Qf[!|3BYfZO2S2oO!|39[!|3Ao!|32!sm$!|3=Z!|3QX!x[:Y!x[AY!x[:Y!x[:Y!x[:Y!x[:Y!x[:Y!x[:Y!x[:Y!x[7Y!x[@!se/Z!u|AZ!u|:Z!u|:Z!u|:Z!u|:Z!u|:Z!u|:Z!u|:Z!u|7Z!u|=!{W>\Q2Qf_!{WB]f^O2S2pO!{W9_!{WAp!{W2!sm$!{W=^!{WQ\!xAA]!xA:]!xA:]!xA:]!xA:]!xA:]!xA:]!xA:]!xA7]!xA>!sc/^!u[:^!u[:^!u[:^!u[:^!u[:^!u[:^!u[:^!u[7^!u[;!zt>`Q2Qfc!ztBafbO2S2qO!zt9c!ztAq!zt2!sm$!zt=b!ztQ`!wx:a!wx:a!wx:a!wx:a!wx:a!wx:a!wx:a!wx7a!wx<!sa/b!uA:b!uA:b!uA:b!uA:b!uA:b!uA:b!uA7b!uA9!z9>dQ2Qfg!z9BeffO2S2rO!z99g!z9Ar!z92!sm$!z9=f!z9Qd!w^:e!w^:e!w^:e!w^:e!w^:e!w^:e!w^7e!w^:!s_/f!u#:f!u#:f!u#:f!u#:f!u#:f!u#7f!u#7!y]>hQ2Qfk!y]BifjO2S2sO!y]9k!y]As!y]2!sm$!y]=j!y]Qh!wD:i!wD:i!wD:i!wD:i!wD:i!wD7i!wD8!s]/j!te:j!te:j!te:j!te:j!te7j!te5!y%>lQ2Qfo!y%BmfnO2S2t!y%:o!y%At!y%2t!y%An!y%Ql!w&:m!w&:m!w&:m!w&:m!w&7m!w&6!s[/n!tK:n!tK:n!tK:n!tK7n!tK3!xM>pQ2Qfs!xMBqfrO2S2u!xM:s!xMAu!xM2u!xMAr!xMQp!vh:q!vh:q!vh:q!vh7q!vh4!sY/r!t1:r!t1:r!t17r!t11!wq>tQ2Qfw!wqBufvO2S2v!wq:w!wqAv!wq2v!wqAv!wqQt!vN:u!vN:u!vN7u!vN2!sW/v!so:v!so7v!so/!w=>xQ2Qf{!w=ByfzO2S2w!w=:{!w=Aw!w=2w!w=Az!w=Qx!v4:y!v47y!v40!sU/z!sU7z!sU,!va>|Q2Qp+01@!vdB}f~O2S2x!vd9!sh,!vg<x!vg2x!vgA~!vgQ|!ux7}!ux,g01`Xg00W]S2y!$wm%2B!u,$p+01AO2S2zO2g01a:S2{Q1ZQ!sN,zO2Q1WQ2z!s:+O2Q2T!sH1O3!s91!t'$Ap+01BO2S2|O2Q2SQ!t%3!sL$!s'$CO2S2}!t8&}!t80!x';p+01D!x-&!$>B8f!wt<!$>3A!ta$Ep+01FO2S2~!x'-!u3,~!x1@!sc$!x4F1!v06C!uQ$O2S30O2g00[4S31g00[US32g00\^S33Q2L!t2$g00]eS34!s_$g00^jS35Q1;Q2`Q1;!u?$!s1,D!s1%!t?-!s@$,2WBQ2aQ1;O1O3O3S36O3O3g00`GS37!s0$aOS38g00bSS39O4S3:O3S3;g00cXS3<Q2dg01a^S3=g00f3S3>g00g<S3?Q!s%~!s%&g00g[S3@O1O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bg01kjQ1KQ18O1S3cg02=n!s6$7O1S3dg01m3Q3>Q!s[%e!s1$!sk$fO2O2S3gO2S3hO4S3iQ2aQ32O1g01_GS3j!xR$!yb$D!xp$O2S3kQ1;!z'/g0211S3lf0Q1[Q1\Q3cO2S3mO2S3nO2i221z!ze$2Q!sw%!sh4f0!{/&2g011eS3oQ!%,J+tO1S3pO1S3qO2S3rQ1ZQ1XQ1\O2S3sQ1WQ1XQ3qO2!s?'!tR%!sS$tO2!|C+000S3u!sV&!sd%vg00m[S3wg012MS3x!s`%f1O3pB0000i232Ha!ti$3S3yQ3vQ3w!tA'!t'/!sF$zQ!u/%3dO2S3{Q!tl,d!tl3!sH$|!tl3}!t/&!tW&d!tW,!tQ'~!tQ1|!tQ240!tQ&1^O2S41!tQ,1^!tQ,_!tF242!tF01^!tF443!tF0!sh0!sF$4!uq'cO2S45!uq-c!tF+3m!tF36!uf1c!tF57!uf1m!tF38!uf'uO2S49!uf-u!w92!sH%:!tQ3;!uq1u!tQ5<!tQ0!sh0!sF$=!tQ'!%%E&2S4>!tW-!s=+!t]1!sT-?!tc3@!tc1!sQ&!ti5A!ti1?!ti3B!ti'B!t;,C!ti-B!ti9!sT-D!ti3E!ti1B!ti;F!ti1D!ti3G!ti%g0131S4H!t@,I!tn,!s=,!tn0!sT/J!tn3K!tn0!sQ'!tn5L!tn1J!tn3MQ1;!s%&2ag014JS4NO1g0156S4OQ!s3&fTS4PQ1;g015VS4QQ1;f2O2S4Rf1Q!s5%3O2S4SO4S4Tg0164S4UQ1;!sd$6RS4Vg0176S4W!s;'7aS4Xg018@S4YQ4Yg018`S4Zg019dS4[Q!sQ&Q4XQ!sG$Q!sB$:HS4\!tX%<=S4]!u3$!tJ$^g01;VS4_g02:6S4`Q1;Q!sG&!%=:%2S4a!s9'<!s9+bO3O4g01<`S4cO7S4dg01=dS4eQ4YO1Q4dO8g01>m!ta,ZO2S4fg01?Of0f2g01@AS4gQ2Sg00daS4hO2S4iQ!%$,&@[f0f2O2Q4hO3dg01AG!tS$Xf1O3O4S4ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xV$7i284__x!#9S$8i294__x3!s4$9!xO,1Zf0Q2Bf1!x%%k!z-$f1Q2Bf2f3!#BD$!y2+7!s+$8!s+$9f0p+01Vp+01U!#:l+AO4i2:7__arith!tf$:i2;7__sat65!s7$;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%70!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&4!s7$Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7%8!tx%JQ3lQ3kQ3mO2S4lg02?h!s6%Q3rQ3uQ3yQ3zQ3{Q3}Q3~Q40Q41Q42Q43Q44Q45Q46Q47Q48Q49Q4;Q4<Q4=Q4>Q4@Q4AQ4BQ4CQ4EQ4FQ4GQ4IQ4KQ4LQ!~6/!~<&`Q4Ng01cjS4mg01dVS4n!|V%e?S4oQ1;Q3EO2S4pQ!s?$Q!s:&DO2S4q!s4'@O2S4r!#Fk$1ehS4sO2Q2aQ4NO1O3S4tQ!#3;%Q4P!sk$!s+3g01g2S4u!|W$f5!#3C%5O2S4vO4f5Q!sA&O4f2!s2-!sv+!s_,!t$/S!s_/S4w!sF,!t,$4O2S4x!sJ1yO4O4O4S4zQ!#4X%Q4V!#3{6Q!#4:8Q4\!t/$^Q4_g01AfS4{!uV%;3S4|!w=$\O2S4}Q11Q1]!v>%~O4Q4cO7S50Q!#3f'V!#5B99@S51!taV!tK%XO2S52g01>FS53Q4a!tI&!scBaQ53Q4^!sS&O7S54!txB!swA52!sw$]Q1;Q2@O2!uw+5!s}m:!s}-6!s}m=!s}-7!s}+!wYW!s}&`!yH'aO3S58!wWH58Q4_Q!yr$Q4}Q19O3!wb+O8!s$'Q4fQ4jpB212!#56$!#5'$6!#8n$!#8f$!#8^$i2K4__x4!s4$Ki2L4__x5!s4$LQ!#3;11Zf0Q1_O2S59Q1V!#?+$f2O2Q1W!%;'$O2S5:!s>&6O2S5;Q!s%%!sT'Q2Bf5!sA%<!#@o$5<Q3m!#9d/!s+;!#9|1!s+$K!s+$Lf0!%S#,!%S9&!#A=&!#:K+p+01Op+01Pp,:Hdistbits0p,9Hlen!s2&6H!s/$O:S5=!vT$:!s+$;!s+$<!s+$!s>%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$JO3S5>O6g02@KS5?Q3dQ3kO2S5@g02ATS5AQ3k!#8p~!#8p6!#7b-!#5jC!#4mCQ!#3=D!~`E!~'E!}Nb!#6%$28Q!%Hj8!s%Y8!%G26O1S5B!s?9!sE'CO1S5DO2Q53Q!~{Q!#8?$KQ!si%E!#4e'!#3$X!~x%!~p%S5F!y>359Q5:Q!~G25DQ!~>-!tQ$!~>`S5GQ!}D~!}D12S5HO6Q1Zg00iCS5IQ3:Q3bO2S5JQ!s4&hO2S5KO2eQ!#b%+!s?$iO4eg00jHQ32Q3;O2S5LO6g00jiS5M!sQ/2`!sI$!#\k'O3S5NO4S5OeQ5Og00l1S5P!sJ$!t1'GQ!#c/$DQ!#c&1F!#c5-!#b\$Q37O3Q38Q39O4S5QO3S5RQ5Nf0O4Q!tX+GQ5QQ!tE%SeQ5Sg00m@S5T!#i~'!sy%2\O2S5UQ1!#gU$!$@F2!sK&ZO2S5V!sK&F!uH%W!sN51vO2S5XQ1Q!#hw+!sR$Y!sR6zO2S5Z!$Ag-S5[Q3wO2S5!tc$]O2p+01CQ5TQ5WQ5]p+01B!s4$YQ5\f[!s1$[Q3wfWQ1N!#Cm$O4!t9,!uM$!xF$4!v^&!vz1G!w,/!vz8^Q3fO2!v31!u~$Q5IQ5^Q3e!sD4X!sD-b!sD4Z!sD->Q3?Q3aO1S5_O1S5`!sT&3w!#j'&S5aeQ5aeg00n7Q5^!wT&`g00o@S5b!%n#$o`S5cO2S5dg010iS5e!}t$cQ1MQ3fO4Q2`Q5dQ!s=,TQ3e!s=6uQ3b!s=6yQ5`O4Q2aQ5d!#i|$O3O3S5fO3S5geS5hQ5gQ5T!#>H'p+01HO2S5iQ1Z!s3$!#?A%jO2S5k!sN$!sQ-GO2S5l!sQ&G!sQ&mO2S5n!sQ/!#oa,S5o!#m3/4:O2S5pO2S5q!t+0!yo$2S5rQ1Z!#l:$3tO2S5sO2S5t!z&&uO2S5!zw$w!yg$iQ5j!#=%~LQ4Mp-0!zH$!#Mf$!#<}+QQ1;f1O2!#=+C!#Eq\!#Ig&S5xg01=@S5y!s[7f3O6O!#<b,x!#9OBi2M4__p!#WO$!uW'!wP'f0O2!uN$!s4%1!#W$5Mf0Q1Wp+01Yp+0!#LC$z!s5+SO!#U5$!#8r~B212JS5{!#Bn~!#Bn6!#Tc&Q4m!#T@&!#TI'q!#TR0AO2S5|Q!#TG$O3Q!#TD15}!#TD>!#SX%6!s<1!z1$6O2f6!#T4,!s2-!s4%!sX/R!sQ3!s=%x!s\1!#Tz-!tN9S!t5;!sO3v!t$3O4S5~!#T|`!#aR'bO1O2S60Q4_Q!#b%2~!sB%1Q4^!#NK'!#Q+_61!t5$!#Us'62!#G@d!#REL3!#RE+63!s}f60!su+!#V9l1~!tt-!#JW+50O8S66!#Febi2N4__x!sL%NQ!}@51Zf2!#R%$0O2!#dg$6!#:2$67!#G2+5;Q67!#FuC!#F{C!s+$N!#eK$X!#RF5!#;$+!#RO,YfDp+01R!#RG=7Hwnext!#RQ,!#6&$!#H0~!#H0$4Q5TQ5nQ5v!s/$lQ5m!#<:~!#<:,!s%2!#5a,!#31a!~y0^Q61!~iL!#=<\61!{i+8Q!#=798!#=7/!#3E[!~hE!~;E!}^/xO8S69!}^c!}V%!#?20!}_90f5!}_%VQ5;f7O2!}\05;!}\k!#@3'!#?|%!}eKX!}e%S!}eP!#Ro~!#Ro,p+01A!}j&qQ5u!s/$oQ5p!tb/!s0&1!sN&tQ3!#GN$rQ5sp,3HW0!#oI~!#oI;!#Ad+5|!#A[0?Q3@O1O2!#A]%!#A[1!#AX8!#n+2!s63v!#mj/6:!#@n6!#@d&!#o5-5Q4y!#oT0O4!#4<B!}Hg!#<]L]!#<]'!sz_g01g!uv%^!t#'{O2S6;O3!#iL01Q3pO1O3S6<!#B/f!#6,%;!sr4!#D'?^Q4_Q!tO+!#4ZbQ!#4H2WQ1Xf4O2S6=Q!s%%1ZQ1hf3f4O2Q3tO2Q1YQ1Zf5Q!$782!#4JR!#j=?g01h3!wc%iF!#SC&p,2WB!#jCD!~8$1p,4HWN0O!#48$!#>}~!#>}&!#Zf$S6>!#Zi'!#PQ%g01BIS6?!#Zk%F!#Zk2H!#Zv-!#Zk66@Q3_O2S6A!#cE$6AQ1_!#91&!#Vd'6?Q6@Q3`O2S6B!sO&B!sO>aO2S6C!sO&CQ4:!sO:5!tI$D!sO&D!xg$O2!#[2-6EeQ6Eeg01CNQ6@Q2`Q5bg01DXS6FQ1;O2S6GQ5eQ!s4$Q3_Q1_!#ZM$!s=0`!s=9aQ4:!s=55_Q3t!#Z{$6GO1S6H!#Z~'6IO2S6JeQ6JQ1NQ3weQ3weg01E7!wI&G!wI3I!wT/!wI6Q6HO2S6KeS6LQ6KQ1Ng01FA!#c7%K!s}&H!s}3J!t0/!s}72a!vH%GKS6MQ2SO2O1S6NO4S6OeS6PQ6Og01HRS6Qp,2fxQ2Lg01I_S6RQ3!u'$2SQ2dQ2aQ2S!#4K$Sg01JkS6TQ5fQ6IQ6N!uW2K!tn/!tc%S6UQ37!td%Q2P!&5f%2P!&Jv&9Q2P!&Jv$6Vp+01LQ2Rg01L4S6Wg00h:S6XQ2VO1S6Y!xl$cQ3>Q3@!$Jl$!s4&!#:{%1S6Z!s<-AO1S6[!s7-BO1S6\!s7-CO1S6]!s7-DO1S6^!s7-EO1S6_!s7&5`!s/33>Q3H!tY0I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s4,g!s=-Z!sK0[!s40\!s40]!s4,b!zU$c!#d`+!s$KS6`!s95a!$<d$M>S6bO1Q3?Q5_O1S6cQ!~G3_Q1KQ5!xn$d!~}8!s=8aQ5E!~}8!&=e2!s%v5C!#v,>!s$GS6eO1!uL6@!u5&!sE$1S6f!sJ6!|_%Q!sB8A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=%!#=G+!s$cS6gQ2aQ6MO1!#<?$Q6MQ6M!#<:$h!sA2!s%&cQ1;O2Q6FO2Q5c!sQ%iO9S6jQ5NQ4g!#=,$NES6kQ4O!#{R$2S6l!u>$!s9+Q!sU$O4S6mO2Q1HQ6lg01OOS6nQ2LQ!#=;$4hQ6SQ6Tg01PQQ2P!#=-$g01Q^Q1;Q6UO2Q6NO5S6o!#|e'8Q6mO3dQ4ig01R>S6pQ10f0O1Q10f1O1Q1!#w>$0f2O1f1f0!$fd%;g01R\S6qf3f2O2Q!s/$1O2O3S6r!#Hd$!sN%Q6q!$54$!s/%0O2!sh&0f3O1!sA$!$c'%S6sQ6r!sB&4O1!t$$!sB&g01SFf2!tO%f0n20!$e,&12!s-%0i2O2b!$I+$Oi2P2b!#pu$Pi2Q1n!s1$QS6tQ!uW46spB112O!s+$P!s+$QS6uf0Q19Q2QQ1QQ2PO1S6vQ4gQ1;Q2P!wI%!uR$!sK%!uT$Q19Q6vO2O3dO4i2R1!#I-$RS6wf4f3!u4&L!$g{-g01SjS6x!#C]%J!#C]2L!s1,K!#I#8yg01U0S6zQ6jO1S6{!wh%VQ!&NN&Q!&NI$1W=S6|g01XFQ5fg01YOO2S6}Q6{O2O2Q!#BR$~Q!$gl1L!xB&7!#N$-0!u0%[3S71!#Eo%MQ6yQ6jO4!$jE4JQ!#CQ$MQ2RO5S72!$jH,!#~#$!u;$\8S73!u;%74O!$b,$];S75Q6y!se$g01^CS76!sJ&7O3!$jf%O!$iK/!$kz/!vx+K!vx3M!w'/!vx778Q!vk0!v:5M!v:'9!v:2Q!v5+NQ78!v5:K!$mT%N!v5&:!v5478Q!v$%Q75Q78!sv&!un9!$nh@L!t:&!%nw$S7;!$nk-W!s@,!$nR@M!tP$O2S7<O!$nR57<!$nRC!%oQ;S7=O!$sc/!x+1M!x+3O!s1,N!x+9>!x+CO!x+'?!x+<PQ7>!x+:M!vp&P!vp&@!x+5>!x+/>!sv&!x+3!u]0N!u]3P!uh/!u]8AQ6{f1!u]51I!#75$!uc&P!uc'B!uc<QQ7A!uc:N!uc&Q!uc&C!uc+1!uc'A!uc/A!sv&!uc1!zaAP!t2&!%l=$S7D!za4S!zaF!si$RO2S7E!za8E!zaD!%lo;S7F!za0!w|+P!w|3R!s1,Q!w|9GQ6{f3!w|86!w|-S!w|'H!w|<T!tS&Q!tS3S!t^/!tS8I!x\:Q!wP&T!wP&J!wP+4!x\'I!x\/!ty$T!x\4!uQ57!uQ-T!uQ'K!uQ<U!uQ&R!uQ3T!u\/!uQ8L!uQ:R!uQ&U!uQ&M!uQ+5!uQ'L!uQ/!tV&!uQ0!{,AT!t0&!%j[$S7N!{,4W!{,FUp+01VO2S7O!{,8O!{,DVf1O2S7P!{09Q!{00!wm29!wm$7PO3S7R!wd<X!wd&U!wd3W!s1,V!wd9S!wd:U!vZ&X!vZ&T!vZ+8!wd'S!wd/S!sS%!wd1!tr/Y!tr&V!tr3X!t}/!tr8U!tr:V!tr&Y!tr&V!tr+9!tr'U!tr/!x8$Y!tr/!yVAX!t-&!%g~$S7W!yV4[!yVFYp+01ZO2S7X!yV8X!yVD!%hX;S7Y!yS0!w3+[!w3&X!w33Z!s1,Y!w39Z!w3:Y!v'&\!v'&[!v'+<Q!$EK-Y!tA3[!tL/!tA8\!wk/\!t3%!wk0!tZ3Z!tZ&]!tZ&]!tZ+=!w>$VO1S7^!sH,O3S7_f0i2S1x!vM$S!sz&!s`3!u<+Z!u<3\!uG/!u<8`Q6Y!u<+`!tK&aQ6bO1O3S7a!uD<[!uD&^!uD&b!tb+>Q!u<%!s@%!xp'ef0O1Q7_Q6tQ!#M1'WQ7^!#M%&V!#M%2W!#M%'7^!#M%%!#L|$!#3o&!#fw$V!#fw,VO2dO3Q7^O3Q3jQ1:Q7^!zS$!u43]!u4&`!u4&c!u4+@!$2F$!s?%O3i2T1b!wD$TS7df1Q2Wf0O6!sx5\!sx&!%iT$S7e!sx+?!},&!%in&g01_eS7f!}z>^!ss&!wE%S7g!}z4a!}zF_!u?$O2S7hO1S7i!}}6hO2S7j!~$B`!#8X$k!~'9l!~''f@Q5T!za'!vo-!u$&`!u$/!'67\@O<S7m!ug,1If@Q2ZO2!un,!z<$_O2S7n!#4j7nO!&zE,AQ!&z72!v%7i!v%&_!#5'8S7oO2S7pf0Q5TQ7mQ7og01n<S7q!u_[!zd$f@Q2cQ4ip+01Wf8OAg01oNS7r!up+1UQ2^eS7sO2S7t!~l0]!~l3_!s1,^!~l9ug01olS7vQ6aQ7s!xQ$!#Ho$?Q3d!vX$O1S7wf<Q7sO1S7x!}t$:Q7wO2S7yO6!vO&7tQ7wO3S7zQ!t{+AQ1P!t{%{O2S7|!t{0^!t{3`!u-/!#t=6!ts&{!ts+!x/&f=Q7{O1!tg&!xF,2!tk,|!%r^/!$Yc,fB!$Y;$7}!yd,`p+01aO2S7~O1S80!yg6~O2S81!sl,C!yj:S82!ym01IfD!#FP,a!ys5S83O!%9v$:!wM-!t>$4O1!s<$HQ1:!#PA$!t~%ap+01bO2S85!tH%012Tg021QS86Q1;!sq&1QQ84Q7~!#6}%1:!{]&1QO2S87!%;:%7~!sC$HQ1;f0Q85!sv&2!$3R~!$3R,!$T$3!$LI&1!$1`+!$1^+!$ep@g029O!$fG-!$,[DS88!tW&!#:7$2Bf0f1O2S89Q89!wp$!$+c'S8:f0p+022p+021O!%%/$!$'R~B212JQ84Q5AQ7~!wX~!wX%5FQ5G!$rFB!ut&p+01kp+01l!$rFF!u@$!$g}~!$g}%O6O8Q7}f1O6Q5TQ82Q83Q81f1i2U2_H!xb$U!}W%f<f1g02;YS8;f1Q2c!#7-$f0O5O2i2V2Hr!sU$Vi2W2r!%7E$WO4O4i2X2A!%,v$Xi2Y3A2!%-<$Y!$Ro$i2Z3Hms!s9$Z!s+$Ri2[4__rc!s4$[!sp$Zi2\4Hinv!s4$\f1f0O2n211100001012!s/$0!tF%Ri2]3Hf!t_%]!sSE^2H!'4O$^!sRC!#=n%!sL&0!sL-12S000i2_1e!u-$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!uy%ci2d4Hsc!%0l$di2e3Hs!v$%ei2f2Hc!tQ$f!#k3$WQ30!$b>,Q31!$lR$Q3<Q4hQ3=Q3bQ3hO4S8<!#n\&!%I20WQ3n!sh-!#4z&!sI0f0!sH6!$Ap~!$Ap-!#5G3T!$M'_58Q53Q4b!$Km&8=!$<i'8=!$<7NQ!$;}-89!%#Z%Q4kf3!%9]>!vh+p!$~A'fA!#I=%!#5q~!#5q$4lQ5>O6Q5@Q!$sW$WQ5KQ5J!$s<48<O4eQ5LO6Q!$s&6!ye,O3S8>O4S8?eQ8?Q!$r}$5RQ8>!$r55!sP%@eQ8@Q!$kE'5kQ!$i8-!$cN~!$cN$!$NV5!$cN2!$cE1C!$Hc:S8A!$c@E!$H\&6:!$Gw0!%832R!%8l/5Q4w!$H}0!$Ic<!%8:&8B!$HsC2!$UTY!$T|97O6!$F3C!$Uo-!$UQq!$_@+!$T^]!$TX7Zf4Q1_O2Q1Vf6Q1Wf1!$T_&Y!s%'`!~F+!s+;!$TLB!$mS$!$sW%Y!$y-$X!%2WAYp+01Rp!$TJA!#?2&!#3U$!$_#~!$_#~!$_#?!wy3!}B-!{nE!{L:68!$j#C!%>|0!{4q9!$O6oVQ6=Q1Wf4!$g:%!$O='6=!zrY!#[P$Y!z_BX!zZK!%Jr$!$[t~!$[t/!$NZ%!$Kv%Q!$JB%!$II$6PQ6OQ!$H6+Q!$H1-4h!$H1,8CQ!$H+3!$Gg1!$GM+Q6WQ6XQ2XO1S8DQ!$BO+!$GC+!$G6'!$G-'!$F~'!$Fv'!$Fn'!$Ff'3fQ!$BM58E!#c1&Q6cQ!$5o,!$5_,6iO9S8FQ8>Q4gQ!$5&3!s@$O4S8G!#[Z$6lQ!$4}1!uw%!$4]/8G!$4]$Q!$0d<Q6xQ6yQ6zQ8FO1S8H!$/z7Q6|Q6}Q8HO!$/f'8IQ!$/O3Q!$/J08F!#i`'!$/07Q73!tD&J!#fX&!$-~%Q76!s@&K!$-yI78Q!u208IQ!$-&B!tm/!$,h7!te,!$,h&!t]:!#oN5!$,N0Yp!$,N-!$+/:7>!u:5!$'8A!u:/!$&v7!u:-!$&v%!u:4!tL'AQ8H!$&>,8IQ!$%yB!tL/!$%_7!tL-!$%_%!tL2!vX7D!vX4!$%E'!$#~47GQ8H!$#F,8IQ!$#%?7I!u+0!#~/7!u+-!#~/%!u+3!t:,!#}j>7L!t:0!#|p7!t:-!s\&!t:0!v>7N!v>4!#|V'!#{448IQ!#zx?7S!tr0!#y~7!tr-!#y~%!tr1!#y~07U!sx0!#y+7!sx-!#y+%!sx-!uj7W!uj4!#xj'!#wK<7Z!tX0!#vQ47\!tX/!#uq%!tX0!s`%!#uW2XO1S8!t3$!#uW'8Mf!#W2$!#uR=7`Q8D!t=%!#t]1!#tC/!t$%!#tC68M!#tC/YQ8L!#tC&X!#tC2Y!#tC'8L!#tC=X!#tC,X!#tC$8L!#tC'8LQ!#sR$Y!#sR,!#s80!wS$!&^$'!#s34!#rq0!sT$!us+!#qIF!sX$!#qI'!#nx/Q!#nseb!#ns-!#lq%!#n]'7uQ7vQ8E!#mx+7wQ7xQ7yO6Q7z!#kW/A!#kW$8NQ!#tn&7j!#ku/!#k/9O!#k/2C!$,j$!#ts1S8P!#j~5hO2S8Q!#j~080!#jj&Q!#je2QQ7hQ!#jQ+h!sD$!#jQ%7~!#jQ~!#jQ/88Q!#hR&1p+020!#hR~!#hR0QQ5AQ7h!#hR~!#hRM!ut%p+01jp+01k!#hR~!#hRW8N!~V$5TQ8OQ8PQ7j!#[K~!#[K3!#pd9!#Zi53!${{2!#q-,f3!#Z{/3!s@1!sm?!#[E&3!ss9!t#1!$|wD!%>@FlO2S8R!%2@+61!%>Z,]O!$>H$8S!${2f8SQ53Q8R!sr3!#\@95O6!#RbU!#Zb1!%xX%!%fA%Q1WQ2B!$Xd$f1O2f5!#RREMf!&AG,S!#6V4!|f'2!#fR'fAf]O!#oD$!|G~!|G%i2g2H!$4t$g!#qX%;f1Q!#qS$b!#qS-!sJ$V!s+$WO4!#=4%!#q4%!s2$!#q,%!s+$!#p}%!s+$\!#otG]!sLH!#phc!tl$_!s+$`!s+$a!s+$!#pS$!#p/$d!s+$e!sp$ff0O1n200212T!sq%2!sz$!s'$i2h2b!sy%!%}m$T!$>@@@!$3D%!'gr@|O!&DM;!'glA|O!&IC0|!$>JCB!$>J:!#Ez+ei2i3K!|3&ii2j2K!|K%j!w++0!wR9i2k2K!%p@$k!wX7!sR1l3K2!%p{$l!#viDm3K1!}g%m!sSEn3K2!#>j$n!tUEo3K2!ur%o!sSEp3K1!v7%p!sSEq2K!u%%q!sREr2K!s~%r!sREs3K3!$d>$s!sSEt3K3!s3%t!sSEu3K!#5m%u!sSEv3K2!s3%v!sSEw3K1!y\%w!sSEx3K1!y]%x!sSEy3K1!x-%y!sSEz3K1!s3%z!sSE{2K!t#%{!sR=i2|3HK'!~k$|i2}4Hle!$ho$}i2~2Ho!s2$~i303H!#9z$30i312H7!s2$1i322HK!s2$2i334regs!s4$3i343!sr&34i354opw'!s4$5i361m!s1$6o").
Qed.

(* [comment removed for export] *)
Lemma blk_W2e : forall m len regs,
  KR regs -> getr regs 26 = zw len -> x_wnext X <= len < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x338)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x414)) : word) m s6p_rom)
   /\ KR R /\ getr R 26 = zw (len - x_wnext X) /\ (forall r, reg_in r [26]%bv = false -> getr R r = getr regs r).
Proof.
  intros m len regs HK H26 Hlen.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. cbn [x_wnext ffx_of] in *.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads [(26, EVar 32%nat); (31, EVar 33%nat)] [(32%nat, 2^17); (33%nat, 2^31)] NoRegions
    [len; is_wnext s] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x338)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|].
  split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (26%bv : reg) as A26. split; [rewrite A26; f_equal; brc | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma blk_J98 : forall m opw len regs,
  KR regs -> getr regs 7 = zw opw -> getr regs 26 = zw len -> 0 <= opw <= len -> len < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x410)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x414)) : word) m s6p_rom)
   /\ KR R /\ getr R 26 = zw (len - opw) /\ (forall r, reg_in r [26]%bv = false -> getr R r = getr regs r).
Proof.
  intros m opw len regs HK H7 H26 Ho Hlen.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads [(7, EVar 32%nat); (26, EVar 33%nat)] [(32%nat, 2^17); (33%nat, 2^17)] NoRegions
    [opw; len] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x410)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|].
  split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (26%bv : reg) as A26. split; [rewrite A26; f_equal; brc | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma blk_J9c : forall m dist fout regs,
  KR regs -> getr regs 14 = zw (P0 + fout) -> getr regs 27 = zw dist -> 0 <= dist <= fout -> fout <= ON ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x414)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x418)) : word) m s6p_rom)
   /\ KR R /\ getr R 1 = zw (P0 + (fout - dist)) /\ (forall r, reg_in r [1]%bv = false -> getr R r = getr regs r).
Proof.
  intros m dist fout regs HK H14 H27 Hd Hf.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (27, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^32)] NoRegions
    [P0; fout; dist] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x414)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|].
  split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (1%bv : reg) as A1. split; [rewrite A1; f_equal; lia | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma blk_DCh : forall m dist fout regs,
  KR regs -> getr regs 14 = zw (P0 + fout) -> getr regs 27 = zw dist -> 0 <= dist < 2 ^ 17 -> 0 <= fout <= ON ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x340)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x34c)) : word) m s6p_rom)
   /\ KR R /\ getr R 14 = zw (P0 + fout + 2) /\ getr R 7 = zw (1 - dist)
   /\ (forall r, reg_in r [7; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros m dist fout regs HK H14 H27 Hd Hf.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout.
  symex DPImg.psegs fastC6p 10%nat NoDirs NoReads [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (27, EVar 34%nat)] [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17)] NoRegions
    [P0; fout; dist] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x340)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|].
  split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (14%bv : reg) as A14. symex_reg HR (7%bv : reg) as A7.
  split; [rewrite A14; f_equal; lia|]. split; [rewrite A7; f_equal; lia | fr_weak Hfr].
Qed.

End Walk.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
