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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import L1SymSplitE1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_4p () := KReplay.lz_vm "#$<JI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t_G1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6P6If6_1p7KREGS6pC9!srU3J6S:InffastCtx6ffx_of!tdW8ZlibSpec6zmodel<InflateState:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addrC;!wcZ2DP2Zi4IS6P:is6_LENFIX!sug;is6_DISTFIX!wl{code!wl|code!}<25Logic2eq00C8!tEVPropExec4getrK!#3sC1!#3s=Z!#3N-!tk-4True01C!t'@4BvWf!z@W2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC=add!x{g;!x{&Fast6x_last!s}s5x_end!s|vbeg!s|s7x_wsize!s~whav!s~xnext!y><4lxor!{ce5zaluwK!#<U?5Instr5aluop03!{[@3!u~g6ZIface6wrap32!|8=sub!#509x00I!#50U6CatSim6msteps00!#>k[2DP5DPImg5psegs!#6d`mk!}qY!#@E$D6P6Segs6p7s6p_rom!#;][!#A9'4p3FXG6dwp_pc!wf<8eqb_spec!#:zs8is!|+%!#E5;7reflect!#7f=3eqb!sf<4bool!sc?ltb!{o,5Lists7ListDef6Forall02I!}TY6!}T%8sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!vQ;3appK!vn<list!#>&3!sF31!tpd6NoVals!snd2F0!vLeF0'K!xqj1K!zhA1!#7hF;branch_!sx&!#92c4expr!xC>3nat!sEC!tUl1!#D7eed!~2C1!}Aa9scs!}Bj=!t`%_of_revK!#F?;1I!#H-<!{Je7pins_ok!#6G<prod00I!xTj0K!t7A!#HC<2le!sB<>pow_pos_nonneg!sN<:pow!sJ'!#:rr7is_bits!x882eq!x74!uq,:comparison!#:Q=7!sL%eI4!sG&9micromega:ZM!s1';!s\%!uH$!#Z;-!#7V70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!#6~$!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#=0=!v>$!uvG3!sj<!#`{&2!t~I3!x:<8B!t;&C!{'@CZ!sT$Checker_sound!sXA=!sX0C!zw<4find!vmE7!#:'evv!#7Dc8vb_goalsI!#<r?!#8Ud8f!t7&!sperg!u%&!#<W_6region!uQf;symex!yZ&!#gcffastC!#gcX!#<i0NoReads!#E9`9sym_state01!w9bsentry!#>&[!t_5!#Lfa3run!xme!uK$!t_%!#Li;6length!#o1=N00!#cR@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~Re6reg_i!wre7changed!soesr_pins!v=a5sr_id!#NwA2!wIbinv!x6d4s_pc!sia9mem!#LG_!vR+_logC!#G&68eq_ind_r!#GH9x01!s^83no!#dt<8lt!#]:$!#;h;8BoolSpec00!#SjS6!#^8xsizeK!#@]?!#I</!#BTD5Psatz06!sOK2!tLN1!#JB?3!sD@!#G%E!#h?n7arr_len!w|t9is_window!#X<j3!sok;!sok4!#ASf=!$&8$P_frame!~e<tra!#7Cb6sr_ge!~w=6moduloC3!#<y$7tactics<f_equal_help!#Sq<div_mod!#ge<mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!|Q$8PreOmega1Z;div_0_r_!#sq-!sL5mod!sL'!~YN3!#3VJ4!~F>3P!#ce$!spI5!sOK7!#R/E7!#QeH!#4TE4!sIE5!#`675Fals!#`7f:!#BB$_sub!~Pk9!sok<!#Sv59SatDivModCZ_!{3$onneg!#`0B9mod_smallC!tkd6szwrap!#3n]Aux>!sk%32!td%".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition dpull (inp : arr) (fin hold bits e : Z) : Z * Z * Z :=
  if bits <? e then
    if bits + 8 <? e then (fin + 2, hold + arr_get inp fin * 2 ^ bits + arr_get inp (fin + 1) * 2 ^ (bits + 8), bits + 16)
    else (fin + 1, hold + arr_get inp fin * 2 ^ bits, bits + 8)
  else (fin, hold, bits).

(* [comment removed for export] *)
Lemma geu_szwrap32 : forall opd dist, 0 <= opd < 2 ^ 32 -> 0 <= dist < 2 ^ 31 ->
  (dist <= szwrap 32 opd mod 2 ^ 64 <-> dist <= opd).
Proof.
  intros opd dist Ho Hd. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648 in *. change (2 ^ 64) with 18446744073709551616.
  Z.to_euclidean_division_equations; lia.
Qed.

(* [comment removed for export] *)
Definition dwp_pc (wnext opw : Z) : word :=
  if wnext =? 0 then ((waddr! (AddrP.f_inflate_fast + 0x3a4)) : word) else if wnext <? opw then ((waddr! (AddrP.f_inflate_fast + 0x2dc)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x3e0)) : word).

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : iff_pre DPImg.psegs is6_LENFIX is6_DISTFIX ROD6P_LO ROD6P_HI IMG6P_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr is6_LENFIX is6_DISTFIX S (is_lencode s)).
Local Notation DC := (codeptr_addr is6_LENFIX is6_DISTFIX S (is_distcode s)).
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
      l1sx_open DPImg.psegs fastC6p 30%nat [false; false] [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (27, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat);
         (13, EAdd (EVar 37%nat) (EVar 38%nat)); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63);
         (39%nat, 256); (40%nat, 256); (41%nat, 65536)] NoRegions
        [DC; didx; op; hold; bits; I0; fin; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1); code_val here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x25c)) : word) m s6p_rom) R HR Hfr Hms.
        5: l1sx_ob_sok.
        4: l1sx_ob_fb.
        3: l1sx_cut_vb.
        10-22: l1sx_go.
        3-9: l1sx_go.
        2: l1sx_ob_pins.
        1: l1sx_cut_sc.
        2-5: l1sx_go.
        1: l1sx_go.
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
      l1sx_open DPImg.psegs fastC6p 30%nat [false; true] [RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (27, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat);
         (13, EAdd (EVar 37%nat) (EVar 38%nat)); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63);
         (39%nat, 256); (40%nat, 65536)] NoRegions
        [DC; didx; op; hold; bits; I0; fin; arr_get (ic_input c) fin; code_val here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x25c)) : word) m s6p_rom) R HR Hfr Hms.
        5: l1sx_ob_sok.
        4: l1sx_ob_fb.
        3: l1sx_cut_vb.
        7-20: l1sx_go.
        3-6: l1sx_go.
        2: l1sx_ob_pins.
        1: l1sx_ob_sc.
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
  pose proof (isl_sane _ _ _ _ _ _ _ (MEMI_scalars C SV m ob HM)) as Fsane.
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
  ltac2:(KReplay.run1z (kr_t_If6_4p ()) [] "#':8p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;g003;Q!t<$3gS1<!t3$!t'&=O1S1>Q1:O2S1?g004Lp,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1@g006bS1Ap,1sO1g008>S1B!s4+9[S1Cg00:iS1Dg00<8S1Ep,1Sg00=H!sM%O4S1FQ1CQ1DQ!sC+>d!sC,Gf0O<g00@AS1HQ!un$@[S1If1g00A]S1JQ1>g00B@S1KQ1<!s%$!u\&LO1S1Mg00B^S1Ng00C:S1OQ1>Q1MO2dO3O2g00C]S1Pf2O1O3g00DbS1Qg00E=S1Rg00EYS1Sf3O2Q1Rf3g00F7S1TQ1K!vm/UQ!tJ&!wv$VO1S1WO2S1XO2O2Q1QQ!u1$Q1If3Q!u#$Q1UQ1NO3S1YO2Q1P!wC$O1O3!sS9!t;%!w{$ZO1!s`&[!s`'ZP!s`C2!v4/\O1S1]!sm+^!sm&1S!sl@<Q!vm%_!s_+`!s_$g00FTS1a!yG$g00G1Q1@O1O2O1S1b!sw>6!so+c!so$Q!sj$P0g00HH!sj-d!uQAZO1!so+e!so3I^!so-f!uTA2!uW&g!sw-h!uY'K4!so%1S1i!t^A_!se-j!se'LL!se+k!tTA_O1S1lO1S1m!sk&n!sk'Md!sk$S1oO1S1p!sn>5!tP+q!y:'WB!xLC4O1S1r!s`+s!vj&FO1S1t!ujAr!uj-u!s^&GO1S1v!s^A<!{:&w!sf-x!ue'O<S1yg00OZS1zg00PbS1{g00QNS1|!{3$Q!#4$&O3Q!s9&!xX%}!u`A!t=/~!t}&yQ1zQ1{!sn'Q!#4u&!t%220!t%ArO1S2!t++22!zO,1S!}C-2!#4W&!s%2\!#7n$!s$4!tI$3!vkA]!uL,24!tF'!{r%WBg00Qlg00S>Q1o!sX$!uH&O2!s4/S25!t3>=!t-+6!t-&!v8&1S27!s^>\!s^+8!s^&KQ!|u%S29O3!uH<!}@-2:!s`&UO1S2;O3O2!s$Cg00S[S2<Q1?!s%$Qg00T5S2=g00U9S2>g00VAS2?p,2fxf5!tJ$9!wk-<!~u'!wt5!s;$2!u7$@!wq1S2A!s51B!u7&Cf7g00WCS2DO5Q!tD'0g00XOS2EQ1of6O2f7Q2DO!wK$0Q1>O1S2F!v>,1f0O2S2GQ1If6f0O2O3i201rpB1120O2i211RpB0121O2f2!s_,5Q!#9^?6Q!#9C?6Q!#8s>6Q!#8X$b!s>5cO2Q!#7f36Q!#7N$f!s>5hO2Q!#6^36Q!#6F$k!s>5nO2Q!#5_36Q!#5L?6Q!#51$t!s>5uO2Q!#4a36Q!#4A$}!s>5~O2Q!~o46Q!~T$!}d46Q!}L$!|o46Q!|\$!|O46Q!|<$!|/16Q!{o$!{gI!su07!xQA7!xQ@7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQA7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ:7!xQ77!xQMQ!#53,Q2=Q2>!#3^'9Q2Cf;Q!#3r0Q!#3m$:O2!sA&O3Q!#3e'!#3\$:!#3\$!#3W&!#3R'0!to,9!y`A:!y`@:!y`::!y`::!y`::!y`::!y`::!y`::!y`A:!y`::!y`::!y`::!y`::!y`::!y`::!y`::!y`7:!y`N!ss/;!x0@;!x0:;!x0:;!x0:;!x0:;!x0:;!x0:;!x0A;!x0:;!x0:;!x0:;!x0:;!x0:;!x0:;!x0:;!x07;!x0K!~h>=Q2Cf?!~h9>O2!sA&!~h5>!~hE=!y?@>!y?:>!y?:>!y?:>!y?:>!y?:>!y?:>!y?A>!y?:>!y?:>!y?:>!y?:>!y?:>!y?:>!y?:>!y?7>!y?L!sq/?!wh:?!wh:?!wh:?!wh:?!wh:?!wh:?!whA?!wh:?!wh:?!wh:?!wh:?!wh:?!wh:?!wh:?!wh7?!whI!~#>AQ2CfC!~#9BO2!sA&!~#5B!~#EA!xw:B!xw:B!xw:B!xw:B!xw:B!xw:B!xwAB!xw:B!xw:B!xw:B!xw:B!xw:B!xw:B!xw:B!xw7B!xwJ!so/C!wN:C!wN:C!wN:C!wN:C!wN:C!wNAC!wN:C!wN:C!wN:C!wN:C!wN:C!wN:C!wN:C!wN7C!wNG!}E>EQ2CfG!}E9FO2!sA&!}E5F!}EEE!x]:F!x]:F!x]:F!x]:F!x]:F!x]AF!x]:F!x]:F!x]:F!x]:F!x]:F!x]:F!x]:F!x]7F!x]H!sm/G!w4:G!w4:G!w4:G!w4:G!w4AG!w4:G!w4:G!w4:G!w4:G!w4:G!w4:G!w4:G!w47G!w4E!|i>IQ2CfK!|i9JO2!sA&!|i5J!|iEI!xC:J!xC:J!xC:J!xC:J!xCAJ!xC:J!xC:J!xC:J!xC:J!xC:J!xC:J!xC:J!xC7J!xCF!sk/K!vr:K!vr:K!vr:K!vrAK!vr:K!vr:K!vr:K!vr:K!vr:K!vr:K!vr:K!vr7K!vrC!|5>MQ2CfO!|59NO2!sA&!|55N!|5EM!x%:N!x%:N!x%:N!x%AN!x%:N!x%:N!x%:N!x%:N!x%:N!x%:N!x%:N!x%7N!x%D!si/O!vX:O!vX:O!vXAO!vX:O!vX:O!vX:O!vX:O!vX:O!vX:O!vX:O!vX7O!vXA!{Y>QQ2CfS!{Y9RO2!sA&!{Y5R!{YEQ!wg:R!wg:R!wgAR!wg:R!wg:R!wg:R!wg:R!wg:R!wg:R!wg:R!wg7R!wgB!sg/S!v>:S!v>AS!v>:S!v>:S!v>:S!v>:S!v>:S!v>:S!v>:S!v>7S!v>?!z}>UQ2CfW!z}9VO2!sA&!z}5V!z}EU!wM:V!wMAV!wM:V!wM:V!wM:V!wM:V!wM:V!wM:V!wM:V!wM7V!wM@!se/W!u|AW!u|:W!u|:W!u|:W!u|:W!u|:W!u|:W!u|:W!u|7W!u|=!zI>YQ2Cf[!zI9ZO2!sA&!zI5Z!zIEY!w3AZ!w3:Z!w3:Z!w3:Z!w3:Z!w3:Z!w3:Z!w3:Z!w37Z!w3>!sc/[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[7[!u[;!yf>]Q2Cf_!yf9^O2!sA&!yf5^!yfE]!vj:^!vj:^!vj:^!vj:^!vj:^!vj:^!vj:^!vj7^!vj<!sa/_!uA:_!uA:_!uA:_!uA:_!uA:_!uA:_!uA7_!uA9!y'>aQ2Cfc!y'9bO2!sA&!y'5b!y'Ea!vP:b!vP:b!vP:b!vP:b!vP:b!vP:b!vP7b!vP:!s_/c!u#:c!u#:c!u#:c!u#:c!u#:c!u#7c!u#7!xO>eQ2Cfg!xO9fO2!sA&!xO5f!xOEe!v6:f!v6:f!v6:f!v6:f!v6:f!v67f!v68!s]/g!te:g!te:g!te:g!te:g!te7g!te5!ws>iQ2Cfk!ws9jO2!sA&!ws5j!wsEi!ut:j!ut:j!ut:j!ut:j!ut7j!ut6!s[/k!tK:k!tK:k!tK:k!tK7k!tK3!w?>mQ2Cfo!w?9nO2!sA&!w?5n!w?Em!uZ:n!uZ:n!uZ:n!uZ7n!uZ4!sY/o!t1:o!t1:o!t17o!t11!vc>qQ2Cfs!vc9rO2!sA&!vc5r!vcEq!u@:r!u@:r!u@7r!u@2!sW/s!so:s!so7s!so/!v/>uQ2Cfw!v/9vO2!sA&!v/5v!v/Eu!t~:v!t~7v!t~0!sU/w!sU7w!sU,!uS>yQ2Cf{!uS9zO2!sA&!uS5z!uSEy!td7z!td,g00Y^g00Z@S2!$bC%Q1SO2g00[ZS2I!s[$;Q!sB/3S2Jg00\=S2K!s?02S2LO2Q2Lg00\ZS2MQ2IQ2J!uo=p+01AQ2Cp+01!$'r4MQ1:f2!$Pw9!$Pz-!$U|,!$Po-S2N!$P|0O1S2O!$Po%P!t-%g00]:S2Q!u>+p+01BO2S2R!tG7!t2%!$Qj1S!sy&T!sX4!$Ru-<Q!t]7!$c^%2Vn010!s#$20000!s401!v=,!xq4!t}$!xt:1Q!wn$]WS2Wg00^8S2Xg00_AS2YQ2>!sa$g00`HS2Zp+01@g00aMS2[Q1;g00ajS2\Q1;!wk&\!xu/g00bJS2]Q1;O1O3S2^!y`$bjS2_!s0$d2S2`g00e6S2aO4S2bO3S2cg00f;S2dg00gDS2eg00gdS2fg00hVS2gg00i_S2hQ!s%~hQ2hg00j>S2i!wK%jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;g00j]S3<Q1SO1O4S3=Q2]Q2XO1!~I&;g00kfS3>Q2bQ3;O2Q!s1&!sY&2O3eQ!xd,!sA$=O4eg00lkS3?Q2XQ2cO2O6g00mLS3@!sQ/2\Q2XQ!tC,O3S3AO4S3BeQ3Bg00nTS3C!sj$!t1'CQ!yj%AQ!ye$Q!y`+BQ2^O3Q2_O3Q2`Q!y3$3DO3Q3Af0O4Q!tH+CQ3DQ!t5%EeQ3Eg00ocS3!{d'!{a&!$^A&M!|V%3GO2S3HQ1P!si$!#Z+2!sY&nO2S3IQ1P!{6+O1S3JO3S3Kg010>S3LO2!{y$Q3FQ3KQ3Lf[Q1NO4O4!sv,!t6$!w/$Z!uP&!ua1C!ua7MQ2gQ!xJ%NO2!to1!tb%3>Q3M!x3$!sD$3LO2O2S3OeQ3Oeg010ZS3PQ3M!tB&\g011cS3Q!xt$12CS3RO2S3Sg013LS3TQ1;Q3RQ1MQ3NO4Q2\Q3SQ!s=,mQ3;O4Q2]Q3SO1O3O3S3UO3S3VeQ3VQ3FQ1Qg013lS3WQ1Sp+01DO2S3XQ1R!s3$Q1XO2S3Y!#;U%QQ!sN$!vy,2S3ZQ1R!#8x,TQ1UQ1mO2S3[O2S3\O2S3]!u`$S3^!w9$XQ3Yg014HS3_Q!$s7+l!wq%`O2S3aQ1RQ1SQ1UO2S3b!tE&3`O2!s?'!t6$!sS%cO2!$x=$S3d!s/'e!sY&!sg%fQ3Lg0150S3g!s^%f1O3pB0000i222HapB0122S3hQ!sS$!t?'!t%+pB1!sF$iQ!u&,!~,$jO2S3kQ!tr,j!tr3!sH$l!tr,m!s/'n!t:'!tb%j!tb,!t\'o!t\1l!t\3p!t\'WO2S3q!tT,1W!tT,X!tI,r!s/'s!tI01W!tI5t!tI0!sk,!tI'u!v#-8O1S3vO2S3w!v#-v!v#3!sH$x!t\,y!s/'z!v#1v!t\5{!v#1x!t\3|!t\'!z7$}!v#-m!tT+3[!tI,~!s/&40!v#1m!tI441!tI1[!tI242!tI'!$p5&2S43!tO-!s=+!v'0!sT/4!tf+45!s/'6!tf1!sT&!tl57!tl0!sq,!tl'8!tl'A!t>,9!tl-A!tl9!sT-:!tl,;!s/'<!tl1A!tl;=!tl1:!tl3>!tl%g015TS4?!tC,@!tq,!s=,!tq0!sT/A!tq,B!s/'C!tq0!sT'!tq5D!tq1A!tq3Ef1g016mS4Fg017Gg017mQ!#3`%O2Q3beS4GO1S4HQ4Bf4Q!s3%IQ4;f7!s3&JQ45f:!s3&KQ3~f=!s3&LQ3yf@!s3&MQ3rfC!s3&NQ3mfF!s3&OQ3dp-0Q1;Q2]g018NS4PO1g019:S4QQ!s3'ZQ1;f!v1$Rg01:8S4SQ1;!sB$:VS4Tg01;:S4U!s;';eS4Vg01<DS4WQ4Wg01<dS4Xg01=DS4YQ!sQ&Q4VQ!sG$Q!sB%hS4Z!sB:>LS4!#E;$1?7S4\Q1;!#J]$4]g01?ZS4^g01@A!s>$3O2S4_O4g01@dS4`O7g01AD!t%7f3O6S4a!sH%hS4bQ4WO1Q!tV9Q!tQ$Q!tA$BJQ4_O4Q4`O7O8g01C1!sY,XO2S4cg01CSf0f2Q4FQ2MQ2eO2S4dQ1HQ2Mg01DEf0f2O2Q2eO3dg01E1!uM%f1O3O4S4ei234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zC$6i274__p!s4%7S4f!xY&1Q!{X%f0O2f1O2!zb%f1!za06!s+$7S4gf0!#=L%]!#7U$+01]p+01YO3i287__arith!tO$8i297__sat80!s7$9i2:!s7%78!s7$:i2;!s7&6!s7$;i2<!s7&4!s7$<i2=!s7&2!s7$=i2>!s7&!s{%>i2?!s7%6!s{%?i2@!s7&!s{%@i2A!s7&5!s7$A!s='B!s=&7!s7$B!se'C!s=&9!s7$C!t5'D!tF&1!s7$D!t]'E!s=&3!s7$E!u,'F!s=&!tA%F!s+$;i2G!s=&!tA%G!s+$:i2H!s=&!tA%H!s+$9Q3aQ3eQ3hQ3iQ3kQ3nQ3oQ3pQ3qQ3sQ3tQ3uQ3wQ3zQ3{Q3|Q3}Q40Q41Q42Q43Q46Q47Q48Q49Q4<Q4=Q4>Q4@Q4CQ4DQ4EQ4HQ4BQ4IQ4;Q4JQ45Q4KQ3~Q4LQ3yQ4MQ3rQ4NQ3mQ!~{1!~i$Q!~q&Q4RQ!~`&Q4T!|79!~B8Q4a!|hB_Q!}~$EP!s4$!~D%UO2Q11Q1VO!{}$!}$$S4hO7Q!}d+hO8Q4cQ4e!ve$!w^%!ye%5!{r%!{j'i!{j+f1Q1Rf0Q!%8P&Rf1!#?u2!{j+j!{j$!#FH%]!{j1!t4$!zF%!x9%:!xg%!y+%!s+$=!s+$>!s+$?!s+$@!s+$A!s2-B!sD-C!sV-D!sh-E!sz-!yu&!s+$!yj&!s+$!y_&O4Q3FQ3]Q3L!s/$ZQ3\p,7Hwnext0!s0+1O4Q1NO4S4k!#Kl%!#HY%g01F3S4l!#Kn%C!#Kn2D!#Kn54mQ39O2S4n!#<B$4nQ!%<M,!#IZ&4lQ4mQ3:O2S4o!sO&oQ3[!#;<$!#L#$4peQ4peg01G8S4qQ4mQ2\Q3Qg01HBS4rQ1;O2S4sQ3TQ!s4$Q39Q1X!#Kp$!s=0:Q3[!#Kp$4sO1S4tO3O3S4uO2S4veQ4vQ1NQ3LeQ3LeS4wg01HaS4x!um&D!um3E!um7yQ4tO2S4zeQ4zQ1Ng01IkS4{!#QK%G!ss&E!ss3F!ss7|Q2]!u`%K5S4}Q2MO2O1S4~O4S50eQ50g01L<S51p,2fxQ2>g01MIS52Q2rQ2\!#9^$Q2]Q2MO1O3S53g01NUS54Q3UQ4uQ4~!tK&!tV'G!tV$S55Q2_!tW%Q2!#S'$9!s/$NQ1O!s2%O2dO3S56p+01HQ2Dg01O^S57Q3<Q2OO1S58!wo$RQ2gQ2iO1!s4-h!s7$!s90j!s40k!s40l!s40m!s40n!s4+3N!s=-p!sK0q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4/30!s40!v[032!s403!s404!s405!s406!s407!s4+3;!z8$R!#T~$!s$_S59!#D}$PhS5:O1Q2hQ3:O1S5!{c$!}m3!#d$-!s%;8!#d42!#d:%5<O1!~T8!s|H!s%'!sl$!s$<S5=!t372i!t3Q!s%\!tM$!s$dS5>!u:6!}K%Q!sB8j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!y#932!s=93!s=94!s=95!s=96!s=97!s=98!s=%!#=d$!s$cS5?Q2]Q4}O1!#<j$Q4}Q4}O2O1S5@!sA2!s%&RQ1;O2Q4rO2Q3R!sQ%AO9S5BQ3AQ4F!#=X$QoS5CQ4Q!#iw$2S5DQ3TQ!s9,Q!sU$O4S5EO2Q1HQ5Dg01S9S5FQ2>Q!#=i%eQ53Q54g01T;S5GQ2B!#=_$g01UHS5HQ1;Q55O2Q4~O5!#k5'8Q5EO3dQ4dg01UhS5IQ10f0O1Q10f1O1!#gh&0f2O1f1f0!#x:%;g01VFS5Jf3f2O2Q!s/$1O2O3S5K!#GB$!#x,%5Jf!#PM$!s/$0O2!sh&0f3O1!sA$3!#Y'%5LQ5K!sB&4O1!t$$!sB&g01W0f2!tO%f0n20!#tt&12!s-%0i2I2b!#tP$Ii2J2b!#R/$Ji2K1n!s1$KS5MQ!uW45LpB112I!s+$J!s+$KS5Nf0Q19Q2CQ1PQ2BO1S5OQ4F!|4$B!wL%!uR$!sK%!uT$Q19Q5OO2O3dO4i2L1!#H2$LS5Pf4f3!u4&L!#zQ-g01WTS5Q!#D%%G!#D%2H!#D%55Rg01XZS5SQ5!tf$T!w[%Q!#we%2Mg01Y_S5Uf0g01ZgS5Vg01\0Q3Ug01]9O2S5WQ5TO2O2g01^=S5XO3S5Y!#o2'!ww%S5Z!#o>%I!xH%!#La,0!u3%^]S5[!#F>%IQ5RQ5BO4!#|v4GQ!#D:$I!#|v2!#nQ$!uH$_bS5\!uH&]O2O1g01`eS5^Q5R!sb$g01amS5_!sJ&`O3!#zU%!$/x$!#z9&!#~P/!vx+H!vx3I!vx7aQ!vk0!v0+!v#+J!v#8Q!uz+JQ5a!uz:H!$#r%J!uz:aQ!um%Q5^Q5a!ss&!u[9!$%'@I!t7&!$qm4P!s=,O!#~'6!$ql=!vl1J!vl3K!#J9%b!vo2c!voCL!voBLQ5c!vo:J!u^&L!vo:c!vo/c!ss&!vo3!uM0K!uM3L!y;7dQ5Tf1!uJ51I!#5X$S5e!uS&M!s5%f!uV>MQ5d!uV:K!uV&M!uV11!uV'd!uV/d!ss&!uV1!y?AM!t/&!$n\$S5g!yB4O!yB=!$ny/S5h!yE0!vp+M!vp3N!vp5Q5Tf3!vm86!v^%i!tA&P!s5%j!vm>P!tF&N!tF3O!x87k!w@:N!v7&P!v7&l!v7+4!wC'k!wC/k!sS%!wC3!uG57!u8%m!uG&Q!s5%n!uG>!vg'O!uG3P!uG7o!uG:O!uG&Q!uG&p!uG+5!uG'o!uG/o!sS%!uG0!ybAQ!t0&!$le$S5q!yb4S!yb=!$m&/S5r!yb0!va29!vR%s!sa&S!#3FAT!v^&R!v^3S!v^7t!v^:R!uT&T!uT&u!uT+8!v^'t!v^/t!sS%!v^1!te/U!te&S!te3T!te7v!te:S!te&U!te&w!te+9!te'v!te/v!sS%!te-!xCAU!t-&!$j'$S5x!xC4W!xC=!$jH/S5y!#3#0!v#'W!v#&U!v#3V!#3/6!u|8V!tt&X!tt&z!tt+<!$/j/V!t13W!w27{!vO/{!s~%!vO0!tM3W!tM&Y!tM&|!tM+=Q1P!#^,%}!sH,O3S5~f0i2M1x!v0$M!sz&!s`3!u/+W!u/3X!u/660Q58!u/'60!t>&]Q5:O1!u4>X!u4&Z!sH$!tO+>Q!u%%!s=%!|n'ef0O1Q5~Q5MQ!#GG'PQ5}!#G?&O!#G?2P!#G?+}!#G?%!#G:$!~/'!sM%O!#as,OO2dO3Q5}O3g01c1S61Q1:Q5}!yt$!u63Z!u6&\!wD%62!u9+@f0!s?,O3i2N1b!w6$Nf1Q2Pf0O6!su5Y!su&!$k:$S63!su+?!{X&!$kT&g01cOS64!|M>[!ss&]!ss&!#Bj4]!|M=\!#Bj6f@Q3F!t7&!ua/!su&\!su41IfAf0O2S66!s~&[!s~/f0Q2Ff9f0!#yo%5XO2O2i2O2r!$$/$OS67O4O4i2P3Hms!x&$P!x0%i2Q4__rc!s4$Q!sT$Pi2R4Hinv!s4$R!%oK$n211100001012!#Nr%!sF$Li2S3Hfr!s3$S!sSET2H!%ox$T!sRC!vK&!sL&0!sL-12M000i2U1!#r`$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!uy%Yi2Z4Hsc!#y^$Zi2[3Hs!v$%[i2\3Hw!tX%\f0O1g01ciS68Q2J!s3$dB!$IG/AO2g01ddS69!$:$-!sA&Q3W!s0$!$:Q,Q!$J01AO2O3Q2RQ2MQ!sj5C!sj+C!sj0!#8F>E!zw&!%G:4!$Le%2TQ!$J42!sV,!{58!%GR:1!t~3DO2Q2W!$C6/FQ4yO3S6:Q2dQ5XQ2fQ3;!$Dm'4S6;Q!$D4$!sE$g01eHS6<!sJ$NO4S6!$DJ-6>f4Q68!#4T%3>Q4yQ3;O2S6?!s4'!$Em+O1e!tT1Q6;O4eS6@!tq&6:Q6!$Fm/RQ!sn,NO2S6AO2!sj4=O4eQ!$FV$6:O2S6BO6O6!$E4+!sL$!uH%6;Q6>O3O4S6CeQ6CQ!$FI1GQ4|O3S6D!sV'=!s_,!uk-EO3S6F!$FB0GQ4|Q6FO4S6GeQ6GQ!$F=1FQ3GO2S6!$F/&G!$F/6!%KF$S6IQ3JO3S6JQ!$Et&DQ3FQ!s6$f_!$Et36!$Et0F!#;#%55!#:r1KQ!$E_46!$E_&6K!$E_36LeQ6LeQ3PQ6K!u;&UO3S6MeS6NQ6M!$Da$!#yX$p+01HO2S6O!$-6%H!$D\$6PO2Q!$Cq$6OQ6P!$&J~!$&JVQ4fQ!$0<,a!$0<'ap+01]O!$#P~!$#P]!ve~!veZiQ!$'70a!ve~!velO4Q!$&b2Q4lQ5R!$&2$6Q!$%a$6Q!$&295R!$&2$6R!sO&R!$&216SeQ6SeQ4qQ5RQ4uO2S6TeS6UQ6TQ4wQ4xQ5a!$$X$6VeS6WQ6VQ1NQ!$$V'K!~4&I!#F52J!#II54~O4S6XeS6YQ6XQ!$$<+Q!$$7-5X!s/-!$$@&O3S6ZQ!$$=1JQ5b!$$,/!#bW$LQ2DQ!$#f%SO1S6[Q59!#GE&Q5;Q!#lJ,!#l:,5AO9S6\Q6FQ4FQ!#k]3!s@$O4S6]!#k]&Q!#kX1!to%!#kS,Q!#kN%b!#kN%S6^!#kQ,6]!#kQ$Q!#gX<Q5QQ5dQ5SQ6\O1S6_!#f{2Q5Uf0Q5VQ5WQ6_!xH$5XO3S6`!#6?%5ZQ5fO3S6a!#]+@6\!#]+8!vp%!#]+$S6b!#>],!#]/+\!tl&c!#]73_!s@&dO!#f=NL!yb3M!#Lq6eQ!v,0!uh/!#]K&!#n`$6f!uq<NQ6e!uq:L!#AM%N!uq&g!uq46eQ!ui,6e!sv&!ua9!#Ba5!#_h0Tp!#_h-!#_H1!xz,k!uk=5jO3S6h!#^l=5k!ub/!#^#,!x;+k!uH-!#^#&!uH4!tZ'oQ6_!#dI,!tZ,eQ5nO3S6i!#^#=5o!tZ0!#]:+!#cx'o!tZ/!#]:%!tZ2!vt7q!vt4!#\z'!#\Z1!z-+Q!z-3R!z-7jQ6_!#cA,!ue,!#c8&T!z-'k!#]7=5t!un0!#\J+!#bK't!un/!#\J%!un3!tQ3!#bB&U!tQ'l!tQ<UQ5v!tQ0!#\6+!#aU'v!tQ/!#\6%!tQ0!w?7x!w?4!#[v'!#[V1!u10!#`j&W!u1'm!u1<XQ5{!u10!#[C+!#`$'{!u1/!#Zp%!u11!sx/YQ60!sx0!#Z4+!#_;&60!~D/!#Ya%!sx-!v%6!#VG,!v%'[!#MC<!%Bx/S6n!#^y8[!zj&Y!zj3Z!zj7!|k0!#V:,!#^b0Z!sr3[!sr7p!uv/pp+01\!uv1!t3%!#PH+!#^H$SO1S6qp!#XF,S6rf!#S0$M!s[:!th+[!th3\!th7sQ6[!th+s!t9&!#^C&S6t!tp1!#8&,\!#8&%^!#8&%!}<,>Q!u&%!s@%!#^I06r!#^I/TQ6q!#^I&S!#^I2T!#^I'6q!#^I=S!#^I,S!#^I$6qO3Q!#^D$6qQ!#^D6^!u4&`!u4&v!u4+!#^D%`!u3+012NS6wf1Q2T!#^B8]!ss&!%Cn$S6!}|,?!zy&!%D0'!#^=?_!sn&a!sn&y!{i4a!{i=`!{i1z!#^@7!u]-!sx&`!sx4!#^7'_!sx1{f0Q!#]r$!wL$!#]k%!s+$!#]c%!s+$R!#\ZGS!sLH!#]Nc!tl$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[i2]3Hwl!sw$]!zi$!#[J$D!#[J/!#Wj'!#Y7,2eQ!#Y2-|!#VE-}Q!#XH/|!#XH,3WQ6AQ6?!#X=5|O4eQ!#X2A}!#X2$~eQ6~!#X2%!#Wz+|Q6EO3S70!#Wg570O4S71eQ71Q!#U8$!#Ko$!#K]$!#JsB53O3S72!#JcUUO1S73!#JcL74Q70!#Jc7!s@$O4S75!#Jc:!to%!#JG/75!#JGM74O1S76!#JG>76!#JG+77Q!#J9B74!#9A+!#Iw:!tD%8!#Iw5!s@%9O!#IwH6eQ!u2077Q!#I5B!tm/!#Hs7!te,!#Hs&!t]:!#HsCVp!#HsI!u:4!#HeA!u:-!#He8!vy-!#He%!u:4!tL'oQ76!#He,77Q!#HWB!tL/!#HW7!tL-!#HW%!tL2!#HWC!vX$!#HW=6jQ76!#H+,77Q!#GmB!u+/!#Gm7!u+-!#Gm%!u+3!t:,!#GVA!t:/!#GV7!t:-!#GV%!t:0!#GVC!v>$!#GV=77Q!#G?B!tr/!#G?7!tr-!#G?%!tr1!#G?3!sx/!#G?77!#yz3!sx-!#G?C!uj$!#G?'!#Fw<6!z`0!#FL56p!tX/!#Ey%!tX0!s`%!#Ey2UO1S7:p!#Ey-7;!#EyD6sQ73!t=$!#E92!#Dw/!t$%!#Dw67;!#Dw/VQ7:!#Dw&U!#Dw2V!#Dw'7:!#Dw=U!#Dw,U!#Dw$7:!#Dw'7:Q!#D3$V!#D3,!#Cq0!wS$!#Cq=!#CW0!sT$!#CW'!#C7F!sX$!#C7'!#Bo~!#Bo~!#BoI!sp$]f0O1n200212N!sq%2!sz$!s'$i2^2b!sy%^!s+$N!s[$\!s[$1!sZ$12!sZ&12U1112K!sN'212O!#wz<f|Q2Cf~!w1$S7<!w}/MQ1:Q2KQ1oQ1SO2Q!%Dj&Q2QQ1of}O!#x;7!%CI0!t$&!#I>3f}!#HA/7=!~,,e!t{6!tg1E!tM&!t',!sf0i2_3K28!s6$_i2`2K!$q1$`!ws+0!xA9i2a2K!$qc$a!xG7!sR1b3K24!s3$b!$$/Dc3K19!s3$c!sSEd3K2!#NM$d!tUEe3K2!ur%e!sSEf3K1!v7%f!sSEg2K!u%%g!sREh2K!s~%h!sREi3K3!$SF$i!sSEj3K3!s3%j!sSEk3K2!u%%k!sSEl3K2!s3%l!sSEm3K1!y\%m!sSEn3K1!y]%n!sSEo3K1!x-%o!sSEp3K1!s3%p!sSEq2K!t#%q!sR=i2r4Hopw!sN$ri2s2H7!s2$si2t2HK!s2$ti2u4regs!s4$ui2v3!sY'vi2w1m!s1$wo").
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
  ltac2:(KReplay.run1z (kr_t_If6_4p ()) [] "#+76p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Ag006bS1Bp,1sO1g008>S1C!s4+9[S1Dg00:iS1Eg00<8S1Fp,1Sg00=H!sM%O4S1GQ1DQ1EQ!sC+>d!sC,Hf0O<S1Ig00@AS1J!uR%MdQ1AO1S1Kg00EYS1LO3Q1JQ!v<$@[S1Mf2g00A]S1NQ1>g00B@S1OQ1<!s%$!v#&PO1S1Qg00B^S1Rg00C:S1SQ1>Q1QO2dO3O2g00C]S1Tf4O1!t1'Q1Mf3Q!t#$Q1O!vx$<!s+'!t$&UO1S1V!s2%WQ1RQ!s}&W!s}&Q!sx'g00DbS1Xg00E=S1YQ1Lf6O2g013lS1Zf6g00K4!uc&[O2O2Q1Yf7g00F7S1\!tN'!tE&]Q!uZ&!yT$^O1S1_O2S1`O2S1aQ1XQ1ZQ1Lf7O2Q1aO2f6Q!xgBQ1AQ!xO'Q!xJ'Q1GQ1Hf7O<!sy$!v2'8!v2']Q1RO3S1b!u_$!t-$!v\%!sS7!u7%!zR$cO1!s`&d!s`'ZP!s`C!w1$e!s`+f!s`&1S!s_@<Q!xl%g!s_+h!s_$g00FTS1i!u}$g00G1!wB$O2O1S1j!sw>6!so+k!so$Q!sj$P0g00HH!sj-l!uDAcO1S1m!sr+n!sr3I^!sr-o!uWA2!uZ&p!y3%q!sz&r!sz&[O1S1s!t]AgO1!tZ+t!v?'LL!tR%1S1u!tPAgO1S1vO1S1w!sk&x!tK&KO1S1y!sd>!{$$z!s\&{!x}'WB!xDC4O1S1|!u'+}!t>&GO1S1~!ucA|O1S20!sa'21!sa&HO1S22!saA<!{$%23O1S24!si+5!vQ'O<S26g00OZS27g00PbS28g00QNS29!}u$!|t+O3Q!s9&!xS$2:!uf@!t@%;!t@+<!u'%26Q27Q28!sq'!}q+!t+3=!vlA!v1$>!t++?!zM,1S!ur'2!ux'!s%2V!#:9$!s$2!tD$@!vlAeO1S2A!tD+B!tD'!{n%WBg00Qlg00S>S2CQ1K!s^$!uI&O2!s4/S2D!t9>=!t1+E!vU&!v9&1S2F!s^>U!s^+G!ti&OQ!|t&2HO3!uN<p!|\,2I!s`&]O1S2JO3O2!s$Cg00S[S2KQ1?!s%$Xg00T5S2Lg00U9S2Mg00VAS2Np,2fxf:!tJ$9!wl-!w`+!s5+!x+/2Q2>O1S2O!wo%S2P!s/'Q!x11S2R!u:&Sf=g00WCS2TO5Q!tG'0g00\ZS2U!#<|$]:S2Vf<f;O2!t`7!tf'!t45W!t4&X!s]4!u67!t}'!sl3Y!sl&Zn010!s#$20000f=Q2TO5!xS&I!xY00!w|-3!ww+[O2S2\!#74'WBQ2CQ1[f<!wd$!#4D&Y!u`'!ss'1!|_1e!td%!#;h%2^O2S2_Q1Tf=O1O3!#CM$Q10Q1!wR$`Q1JQ2Ug01Y_S2a!vy$ajS2bQ2`Q2[Q!s/&^g00bJS2cQ2`O1O3O3S2dO2g01^=S2eO3S2f!t`,2f1O2S2gQ1Mf<f1O2!tF'i201rpB1120!z2'i211RpB0121O2f7!sk,:Q!#=t?;Q!#=Y?;Q!#=>>;Q!#<{$j!s>5kO2Q!#<13;Q!#;n$o!s>5rO2Q!#;&3;Q!#:j$u!s>5xO2Q!#:53;Q!#9w?;Q!#9\$!#9T2;Q21O2Q!#913;Q25O2Q!#8#3;Q2<O2Q!#793;Q2?O2Q!#633;Q2BO2Q!#583;Q2EO2Q!#4p3;Q2GO2Q!#4P0;Q2IO2Q!#40H!su0<!xQA<!xQ@<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQA<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ:<!xQ7<!xQMQ!#9T,Q2LQ2M!#7|'>Q2SfAQ!#880Q2UQ1:Q2Vf@f!u7$XQ!#6g3A!#6g9!#6J6@!tU$!#6J+!s|%!sV&_Q1TfA!#5},2`Q!#5-'!#4}$@!#4}-!#4x0!#4s'0!v8,>!{%A?!{%@?!{%:?!{%:?!{%:?!{%:?!{%:?!{%:?!{%A?!{%:?!{%:?!{%:?!{%:?!{%:?!{%:?!{%:?!{%7?!{%N!ss/@!x0@@!x0:@!x0:@!x0:@!x0:@!x0:@!x0:@!x0A@!x0:@!x0:@!x0:@!x0:@!x0:@!x0:@!x0:@!x07@!x0K!#41=BQ2SfE!#41;DfCO!#418E!#41MD!tU$!#41+!s|%!sV&_Q1TfE!#41?D!#B<$h!#44LB!zc@C!zc:C!zc:C!zc:C!zc:C!zc:C!zc:C!zcAC!zc:C!zc:C!zc:C!zc:C!zc:C!zc:C!zc:C!zc7C!zcL!sq/D!wh:D!wh:D!wh:D!wh:D!wh:D!wh:D!whAD!wh:D!wh:D!wh:D!wh:D!wh:D!wh:D!wh:D!wh7D!whI!#3K=FQ2SfI!#3K;Hf!tC$!#3K5I!#3KMH!tU$!#3K+!s|%!sV&_Q1TfI!#3K?H!#@VPF!z@:G!z@:G!z@:G!z@:G!z@:G!z@:G!z@AG!z@:G!z@:G!z@:G!z@:G!z@:G!z@:G!z@:G!z@7G!z@J!so/H!wN:H!wN:H!wN:H!wN:H!wN:H!wNAH!wN:H!wN:H!wN:H!wN:H!wN:H!wN:H!wN:H!wN7H!wNG!~f>JQ2SfM!~f<LfKO!~f9M!~fNL!tU$!~f,!s|%!sV&!~f$M!~f@L!~fQJ!y~:K!y~:K!y~:K!y~:K!y~:K!y~AK!y~:K!y~:K!y~:K!y~:K!y~:K!y~:K!y~:K!y~7K!y~H!sm/L!w4:L!w4:L!w4:L!w4:L!w4AL!w4:L!w4:L!w4:L!w4:L!w4:L!w4:L!w4:L!w47L!w4E!~2>NQ2SfQ!~2<PfOO!~29Q!~2NP!tU$!~2,!s|%!sV&!~2$Q!~2@P!~2QN!yd:O!yd:O!yd:O!yd:O!ydAO!yd:O!yd:O!yd:O!yd:O!yd:O!yd:O!yd:O!yd7O!ydF!sk/P!vr:P!vr:P!vr:P!vrAP!vr:P!vr:P!vr:P!vr:P!vr:P!vr:P!vr:P!vr7P!vrC!}V>RQ2SfU!}V<TfSO!}V9U!}VNT!tU$!}V,!s|%!sV&!}V$U!}V@T!}VQR!yJ:S!yJ:S!yJ:S!yJAS!yJ:S!yJ:S!yJ:S!yJ:S!yJ:S!yJ:S!yJ:S!yJ7S!yJD!si/T!vX:T!vX:T!vXAT!vX:T!vX:T!vX:T!vX:T!vX:T!vX:T!vX:T!vX7T!vXA!|z>VQ2SfY!|z<XfWO!|z9Y!|zNX!tU$!|z,!s|%!sV&!|z$Y!|z@X!|zQV!y0:W!y0:W!y0AW!y0:W!y0:W!y0:W!y0:W!y0:W!y0:W!y0:W!y07W!y0B!sg/X!v>:X!v>AX!v>:X!v>:X!v>:X!v>:X!v>:X!v>:X!v>:X!v>7X!v>?!|F>ZQ2Sf]!|F<\f[O!|F9]!|FN\!tU$!|F,!s|%!sV&!|F$]!|F@\!|FQZ!xn:[!xnA[!xn:[!xn:[!xn:[!xn:[!xn:[!xn:[!xn:[!xn7[!xn@!se/\!u|A\!u|:\!u|:\!u|:\!u|:\!u|:\!u|:\!u|:\!u|7\!u|=!{j>^Q2Sfa!{j<`f_O!{j9a!{jN`O!{j1!s|%!sV&!{j$a!{j@`!{jQ^!xTA_!xT:_!xT:_!xT:_!xT:_!xT:_!xT:_!xT:_!xT7_!xT>!sc/`!u[:`!u[:`!u[:`!u[:`!u[:`!u[:`!u[:`!u[7`!u[;!{/>bQ2Sfe!{/<dfcO!{/9e!{/NdO!{/1!s|%!sV&!{/$e!{/@d!{/Qb!x3:c!x3:c!x3:c!x3:c!x3:c!x3:c!x3:c!x37c!x3<!sa/d!uA:d!uA:d!uA:d!uA:d!uA:d!uA:d!uA7d!uA9!zL>fQ2Sfi!zL<hfgO!zL9i!zLNh!zL2!s|%!sV&!zL$i!zL@h!zLQf!wq:g!wq:g!wq:g!wq:g!wq:g!wq:g!wq7g!wq:!s_/h!u#:h!u#:h!u#:h!u#:h!u#:h!u#7h!u#7!yp>jQ2Sfm!yp<lfkO!yp9m!ypNl!yp2!s|%!sV&!yp$m!yp@l!ypQj!wW:k!wW:k!wW:k!wW:k!wW:k!wW7k!wW8!s]/l!te:l!te:l!te:l!te:l!te7l!te5!y<>nQ2Sfq!y<<pfo!y<:q!y<Np!y<2!s|%!y</q!y<@p!y<Qn!w=:o!w=:o!w=:o!w=:o!w=7o!w=6!s[/p!tK:p!tK:p!tK:p!tK7p!tK3!x`>rQ2Sfu!x`<tfs!x`:u!x`Nt!x`2!s|%!x`/u!x`@t!x`Qr!v{:s!v{:s!v{:s!v{7s!v{4!sY/t!t1:t!t1:t!t17t!t11!x+>vQ2Sfy!x+<xfw!x+:y!x+Nx!x+2!s|%!x+/y!x+@x!x+Qv!va:w!va:w!va7w!va2!sW/x!so:x!so7x!so/!wP>zQ2Sf}!wP<|f{!wP:}!wPN|!wP2!s|%!wP/}!wP@|!wPQz!vG:{!vG7{!vG0!sU/|!sU7|!sU,!vt>~Q2Sp+01B!vw;p+01Ap+01@!v}9!sc,!w$H!su$!w'1!t00!w1-!t$$!w4?!s_$!w7Q~!vH6!tI$!vK,g01dBp+01C!tO%2g01ddS2i!ty&!s='Q1Z!s0$!s:$O2!vI&!sD'O3!s7&D!sF&S2jQ2UQ!sm+E!sC$!sm+!sM$E!{g?p+01F!wt&!$A28f!wg<!$A-Jg01f:S2k!$sn$p+01H!wr5Hp+01G!wr5I!wrC!$AHF1!t3&F!v-&g00]WS2lg00^8S2mg00_AS2nQ2!sy%g00`HS2o!sU$g00aMS2pQ1;Q2bQ1;!tx$!s1,F!s1%Q!uW'!s@&!us%cQ1;O!$k?%qO3O3g00bjS2r!s0$d2S2sg00e6S2tO4S2uO3S2vg00f;S2wQ2eg01eHS2xg00hVS2yg00i_S2zQ!s%~zg00j>S2{!$nP$|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LQ2yQ2zQ!s4%MO1S3NO4S3OQ2cQ2mO1f0Q1Yg00kfS3PQ2uQ3LO2S3QQ!s4&NO2S3RO2eQ!xk,!s?$OO4eg00lkQ2mQ2vO2S3SO6g00mLS3T!sQ/2bQ2mQ!tA,O3S3UO4S3VeQ3Vg00nTS3W!sm$!t1'IQ!yq%FQ!yl2H!yw0!yF$Q2rO3Q2sQ!y7$3XO3S3YQ3Uf0O4Q!tX+IQ3XQ!tE%ZeQ3Zg00ocS3[!#4=/G!$sw&QQ1RO3O2S3\!|t/!#8L-!sV0W!sV+]!sV&H!u^%^!sY6rO2S3_Q1T!{w+!sR%`!sR6{O2S3a!#f9-S3bg010>S3cO2S3dO2S3eO2p+01DQ3[Q3^Q3ep+01C!s4$`Q3dfc!s1$bQ3cf!tx$4!s$%!t>,!u]$!xa$o!vy&!w=1I!wH0!w=7f!yO$!vC1!v'$Q3PQ3f!y_$!sD2_!sD,!zc&!z^$gO1S3h!sT4a!sT4!sO$iO1S3j!sT&3c!#5/&S3keQ3keg010ZQ3f!uL&bg011cS3lQ1;g012CS3mO2S3ng013LS3oQ1;Q3mQ1QQ3LO4Q2bQ3nQ!s=,WQ3N!s=6qQ3h!s=6zQ3jO4Q2cQ3n!#59$O3O3S3pO3S3qeS3rQ3qQ3[!u\$ZQ1Lp+01JO2S3s!#75%JQ1`O2S3t!#?`%!sN-IO2S3u!sN&I!sN&!}=$w!sQ/!yz,2S3xQ1Y!#7++1\Q1]Q1wO2S3yO2S3zO2S3{!t70!z4$2S3|Q1Y!#7W$!s\&!$}%$vO1S3}O1S3~O2S40O2S41O2S42!wR$S43O2S44O2!z?$sQ3tg014HS45Q1]Q!s[%6Q1YQ1LQ1]O2S47!u,&3~O2!s?&40O2!#:[$S48!s/'9!sN&!s\%:Q3cg0150S4;!t$%f1O3pB0000i222HapB0122S4<Q!sS$!sd&!t%,pB1!sF$=Q!tj%1OQ17O1S4>O2S4?Q!tg+4>!tg+!v%%!sH%@O2S4A!tl'B!s/'C!t=&!te%4>!te,!t_'D!t_1!sn$E!tb1F!tb'_O2S4G!tZ,1_!tZ,`!vC,H!s/'I!tL01_!tL5J!tL0!sk,!tI'K!v,-8O1S4LO2S4M!v,-L!v,3!sH$N!t\,O!s/'P!v&1L!t\5Q!v&1N!t\3R!t\'wO2S4S!v#-w!tT+3y!tI,T!s/'U!v#1w!tI5V!tI0!sk,!tI'W!tI'!%7s&2S4X!tO-!s=+!v'0!sT/Y!tf,Z!s/'[!tf1!sT&!tl5\!v71Y!tl3]!tl'B!t>,^!tl-B!tl9!sT-_!tl,`!s/'a!tl1B!tl;b!tl1_!tl3c!tl%g015TS4d!tC,e!y^-d!tq8!sT/f!tq,g!s/'h!yj1d!tq;i!tq1f!tq3jf1g016mS4kg017GS4lg017mS4mQ!#3l%O2Q47eS4nO1S4oQ4gf4Q!s3%pQ4`f7!s3&qQ4Zf:!s3&rQ4Tf=!s3&sQ4Of@!s3&tQ4HfC!s3&uQ4BfF!s3&vQ48p-0Q1;Q2cg018NS4wO1g019:S4xQ!s3'ZS4yQ1;f!v:$zg01:8S4{Q1;!sE$:VS4|g01;:S4}!s;';eS4~g01<DS50Q50g01<dS51g01=DS52Q!sQ&Q4~Q!sG$Q!sB%hS53!sB:>LS54!#<<$?7S55Q1;Q1LO2S56g01?ZS57g01@AS58!sA$3O2S59O4g01@dS5:O7g01ADS5;!t/7f3O6S5<!sK%hS5=Q50O1Q!t\9Q!tW$Q!tG$BJS5>Q59O4Q5:O7S5?O8g01C1!s_+51O2S5@g01CSf0f2Q4kQ2Ug00gDS5AO2S5BQ!%8P&DEf0f2O2Q5AO3dg01E1!u^%f1O3O4S5Ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!z]$6i274__p!s4%7!xj&1X!{o%f0O2f!{}$Z!t?%2S5D!z{-6!s+$7f0!#R0%c!#>0,!s6$p+01\O3i287__arith!tR$8i297__sat80!s7$9i2:!s7%78!s7$:i2;!s7&6!s7$;i2<!s7&4!s7$<i2=!s7&2!s7$=i2>!s7&!s{%>i2?!s7%6!s{%?i2@!s7&!s{%@i2A!s7&5!s7$A!s='B!s=&7!s7$B!se'C!s=&9!s7$C!t5'D!tF&1!s7$D!t]'E!s=&3!s7$E!u,'F!s=&!tA%F!s+$;i2G!s=&!tA%G!s+$:i2H!s=&!tA%H!s+$9p+01BO4Q3[Q3wQ4!s/%uQ3vQ46Q49Q4<Q4=Q4?Q4CQ4DQ4FQ4GQ4IQ4JQ4KQ4MQ4PQ4QQ4RQ4SQ4UQ4VQ4WQ4XQ4[Q4\Q4]Q4^Q4aQ4bQ4cQ4eQ4hQ4iQ4jQ4oQ4gQ4pQ4`Q4qQ4ZQ4rQ4TQ4sQ4OQ4tQ4HQ4uQ4BQ!#3S0Q4wO1Q!#3I%Q4zQ!#35%Q4|!|^9!~o8Q5?Q5<O7Q!}D+?O8Q5@Q5!wR%!w0%!y7%5!{G%!{?4Z!{?&S5E!{B$!{8;Yp+01b!#?~$+01bp+01ZO!t0%!yf%!wY%:!x/%!xL%!s+$=!s+$>!s+$?!s+$@!s+$A!s2-B!sD-C!sV-D!sh-E!sz-!y=&!s+$!y2&!s+$!y#&!xf~!xf~!xfN<!#6wA9Q57g01EPS5F!s7$!#8\$]O2S5GQ11Q1^O1O3!#7:'H!y[/H!y[Rf1Q1Yf0!y2$O2Q1Yf1!#F>2!#5q-!#ML%b!y_~!y_l!#3[%{Q43!s/$xQ3zp,7Hwsize0!s0+1!sN%42Q3!#U7$|Q41p,3HW0!zI~!zIX!wy$!s%-2bQ4wg01gTS5Ig01h@S5!%h,$1hiS5K!sJ$|O2Q!s<$Q!s7&zQ2{O1O2!s6'{O2S5L!#aj$1iRS5MO2!{U'O3Q!#Ab+j>S5N!so$N!t3%j\S5O!{-$f5!s;%Q!s63!#B;$5O2S5Pf5!sE'!#Y/$f1Q!sv-!sW03O2f2!sT,!su24O2!sr1!s41!}OD!#A-@Q5>Q!#BE$24O2!|u&!|p+!szc1<Q1cO1!t#v^!szhg01k:S5QQ!#49%!t&%|O2S5RO3Q57Q!#4D%GQ11Q3}O1O3S5S!uDnR!sr3!#6,DQ!tO+O8!s$'!#5]@i2I4__x!#l%$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x!s^%LQ!}92!#<r$4O2S5TQ!s%%1YQ1if3f4O2Q40!#EI'5!#6]$5!#X|0!s+;!#6u&I!s+$J!s+$K!s+$Lf0!%o,,!%o?&!#Nr&g01k]!x5%m0!#F?',2WBp,:Hdistbits0p,9Hlen!s2&6H!s/&3HW1p,4HWN0O!#6J$!#7|~!#7|Z!#eQ1!#A?%g01F3S5U!#eS%H!#eS2J!#e^/!#eS55VQ3KO2S5W!#SD$5W!#;\'!#a?,5UQ5VQ3MO2S5X!sO&X!sO>gO2S5Y!sO&YQ3y!sO;iO2S5Z!sO&Z!y<$O2!#eb-5[eQ5[eg01G8Q5VQ2bQ3lg01HBS5\Q1;O2S5]Q3oQ!s4$Q3KQ1`!#d}$!s=0M!s=9gQ3y!s=6iQ40!#eS$5]O1S5^!#eV'5_O2S5`eS5aQ5`Q1RQ3ceQ3ceg01Ha!wL&I!wL3K!wW0!wL5Q5^O2S5beS5cQ5bQ1Rg01Ik!#n=%M!s}&J!s}3L!t00!s}62c!vK%K5S5dQ2UO2O1S5eO4S5feS5gQ5fg01L<S5hp,2fxQ2Mg01MIS5iQ35Q2bQ2UQ2eQ2cQ2U!#5J$jg01NUS5kQ3pQ5_Q5e!uW2M!tn0!tc$S5lQ2r!td%Q2R!%g>%2R!%|O&9Q2RO2dO3S5mp+01NQ2Tg01O^S5ng00j]S5oQ2WO1S5p!xo$mQ2yQ2{!#x\$3mg01nKQ3jg01oTQ4>g020]Q3h!#t>$5q!y_%r!sa-|O1S5s!s7-}O1S5t!s7-~O1S5u!s7,30O1S5v!s7-1O1S5w!s7&3L!s/'j!sI-4O1S5x!s7-5O1S5y!s7-6O1S5z!s7-7O1S5{!s7-8O1S5|!s7-9O1S5}!s7-:O1S5~!s7-;O1S60!s7-<O1S61!s7-=O1S62!s7->O1S63!s7-?O1S64!s7-@O1S65!s7-AO1S66!s7-BO1S67!s7-CO1S68!s7&!v@,N!sI-FO!te/G!s4+3h!s=-I!sK0JO1!{?$m!#o}+!y{$69!s5/!s$KS6:!#^i$PhS6;O1Q2zQ3iO1S6<Q!~u3K!%o23!s%88!%o86O1S6!w<$>!#4L7!s=8g!t>I!s%'6=!tG9!tM'?O1!#5B7!t3P!s%Y6!ye$@!tn?!s$ES6A!u872{!u8&!sE$1S6B!sJ6!#Iu$Q!sB8|!s=9}!s=9~!s=830!s=9!tA932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=%!#?g+!s$cS6CQ2cQ5d!#6C%lQ5dQ5dO2O1S6D!sA2!s%&mQ1;O2Q5\O2Q3m!sQ%EO9S6FQ3UQ4k!#?J$QoS6GQ4x!$0u$2S6HQ3oQ!s9,Q!sU$O4S6IO2Q1JQ6Hg01S9S6JQ2MQ!#?X$5AQ5jQ5kg01T;Q2R!#?K$g01UHQ1;Q5lO2Q5eO5S6K!$20'8Q6IO3dQ5Bg01UhS6LQ10f0O1Q10f1O1Q1!$+6$0f2O1f1f0!$>F%;g01VFS6Mf3f2O2Q!s/$1O2O3S6N!#KY$!sN%Q6!%|k%!s/%0O2!sh&0f3O1!sA$!$;#%S6OQ6N!sB&4O1!t$$!sB&g01W0f2!tO%f0n20!$=I&12!s-%0i2M2b!#N[$Mi2N2b!#lD$Ni2O1n!s1$OS6PQ!uW46OpB112M!s+$N!s+$OS6Qf0Q19Q2SQ1TQ2RO1S6RQ4kQ1;Q2R!wI%!uR$!sK%!uT$Q19Q6RO2O3dO4i2P1!#KE$PS6Sf4f3!u4&L!$@?-g01WTS6T!#Ez%L!#Ez2NQ!#DH-!#KG56Ug01XZS6VQ6FO1S6W!wh%XQ!&%}&Q!&%x$1ZgS6Xg01\0Q3pg01]9O2S6YQ6WO2O2Q2eO3S6ZQ!$?h1N!xB'[!#Pu,0!u0%^]S6\!#H4%OQ6UQ6FO4!$Ba4LQ!#En$OQ2TO5S6]!$Bd,!$2w$!u;$_bS6^!u;&_O2O1g01`eS6`Q6U!se$g01amS6a!sJ&bO3!$C&%!$AG0!$D>/!vx+M!vx3O!w'0!vx7cQ!vk0!v:5O!v:'d!v:2Q!v5+PQ6c!v5:M!$Ep%P!v5&e!v55cQ!v$%Q6`Q6c!sv&!un9!$G+@N!t:&!%Ih$S6f!$G/-X!s@,!$KWE!$Fi-!%J31!s9$!v7$O!$Fi3!%J<?!s_$!$Fi:S6gO!$K`/!xG1O!xG3Q!s1,P!xG9h!xGCQ!xG'i!xG<RQ6h!xG:O!w3&R!w3&j!xG5h!xG/h!sv&!xG3!u]0P!u]3R!uh0!u]7kQ6Wf1!u]51!#7P%!uc&R!uc'l!uc<SQ6k!uc:P!uc&S!uc&m!uc+1!uc'k!uc/k!sv&!uc1!z|AR!t2&!%G6$S6n!z|4U!z|WT!z|5!zi$S!z|5U!z|C!%Ge;S6o!z|0!x?+R!x?3T!s1,S!x?9pQ6Wf3!x?86!x?-U!x?'q!x?<V!tS&S!tS3U!t^0!tS7r!xw:S!wk&V!wk&s!wk+4!xw'r!xw/r!sS%!xw3!uQ57!uQ-V!uQ't!uQ<W!uQ&T!uQ3V!u\0!uQ7u!uQ:T!uQ&W!uQ&v!uQ+5!uQ'u!uQ/u!sS%!uQ0!{HAV!t0&!%E\$S6w!{H4Y!{HWX!{H5!ss$W!{H5Y!{HCXf1O2S6x!{K9y!{K0!x029!#D+$xO3S6z!x#<Z!x#&W!x#3Y!s1,X!x#9{!x#:W!vu&Z!vu&|!vu+8!x#'{!x#/{!sS%!x#1!tr/[!tr&X!tr3Z!t}0!tr7}!tr:X!tr&[!tr&~!tr+9!tr'}!tr/}!sS%!tr-!yqAZ!t-&!%C/$S70!yq4]!yqW\!yq5\!th$!yq5]!yqC!%C^;S71!#6;0!wN']!wN&Z!wN3\!s1,[!wN872!wN:[!vF&^!vF&3!vF+<Q!$Sg-[!tA3]!tL0!tA74!x--74!t3%!x-0!tZ3\!tZ&_!tZ&!$c>+=Q1T!#fJ$76!sH,O3S77f0i2Q1x!vM$Q!sz&!s`3!u<+\!u<3^!uG0!u<78Q5p!u<+8!tK&cQ6;O1O3S79!uD<]!uD&`!uD&:!tb+>Q!u<%!s@%!xp'ef0O1Q77Q6PQ!#NE'XQ76!#N=&W!#N=2X!#N='76!#N=%!#N8$!#42&!#jP$W!#jP,!&gy$Q76O3g01c1S7;Q1:Q76!zX$!u93_!u9&b!u9&<!u9+@f0!s?,O3i2R1b!wI$RS7=f1Q2Xf0O6!sx5^!sx&!%Dj$S7>!sx+?!}M&!%E+&g01cOS7?!~B>`!ss&c!ss&@!~B4c!~BWbO2S7AO2S7BO1S7C!~K/b!tq$O2S7D!~N3c!~NCbf1O2S7E!~Q9F!~Q'f@Q3[!{/'!w8-!uI&b!uI/!&kU\@O<S7G!v0,!&<d$[O2!v7>!un$H!#5V2a!wQ$!#5V'1MfAQ2^!so$!vl%!v591MfB!#@q,a!#5c8S7IO2S7Jf0Q3[Q7GQ7Ig021f!un[p+01_f@Q2dQ5Bp+01Wf8OAS7Kg0238S7L!v&+!&Zt2!&qK&!&ae&dO3Q2`eS7MO2S7N!#3m/_!#3m2a!s1,`!#3m8Og023VS7PQ6:Q7M!#9]$!wR-g024[S7QQ7HQ4!&Lh%S7Rf<Q7MO1S7SQ4k!~$$RO2S7TO6!w,&7NQ7RO3S7UQ!uS+A!uS&2]!uN,2]!uI-VO2S7W!uI0`!uI3b!uT0!#y=5!uA&V!uA+!x|&f=Q7VO1!t~&!y;,2!u&,W!yR/Q!$ii,fB!zb$S7X!ze>cO2S7YO2S7ZO1S7[!zk/cp!~?'\!s{,C!zn/d!zn,S7]!~$1h!zk&c!zk5S7^O2Q!#6L$!ti-7QQ7Y!$^b$7_O2S7`O1!sI$JQ1:!#Rw$!u<:dO2S7a!|{%!#6X$g025;S7bQ1!t4+TQ7`Q7Z!#8p%1:!|v&1TO2S7cg025XS7d!tQ'g01ci!#99%4@Q1LO3S7eO1S7!uX%;Q7aQ1ig0269S7gQ4@g026VS7hQ7a!z4&!uH$!s3%S7i!u|,g0273S7j!sC'Q4A!w<$ZQ1LQ7Q!uT3eO2S7k!sm&lO2Q1YQ7l!t2&!sx,ZS7mQ!sN&Q1Y!u+&2S7n!xA%Q4@!t'6fO2S7o!t'&pO2Q1ZQ7p!s`$!t'-8AS7qQ!sN&Q7e!uy'h!su3gO2S7r!su&s!vU$!sk,gS7tQ!sD&!sk-!tb4hO2S7u!sk&vQ7u!#5k'7hQ!s?&!s`9iO2!s]&wQ1;f5Q4kQ4lQ!$[,$!w[&4A!x5$xQ1XQ5E!$E=$!sA%S7y!$B9~iQ4jQ!$7N2!$Aj129MS7z!$AO$g02:9S7{!s1&!{2$!&si'S7|!$A_%3!u0$}O3Q5LO3Q5I!sd+;C!s-&l!t3$OQ6@!$B?$!{3$~!$B]/34!$Bn133O2S80!s4'!}{$O3O3Q5M!ve$!u#$Q!tz'Q7}!tM1Q!t-35!t-+!uH$Q7|Q80O3!se-!$C}$}!t7'!t9-!$C{&!$C}+!$C$5!$Co08!$Br%7O2O4f4!sD'Pf8!$C#/2!s]4!$C{48O2!s\/!sh1!$D]-!sj&3!sz:!st%6!st1!$9#%!$NrY!$BcK!'-H%2S81!$@U'!sc?81!$B1217O1O3S8!$CS&!$B3D!s=9g02<U!uDU82g02=9S83Q56!tQ'6!$BjGg02=`!u?$!$Fh'!v&&4!s9'4O2S85O3S86Q83Q5Q!s]%>C!tI%!$HF&OO2O3Q8!$RD+O8!$E0C!x$Z7Q85!wpI5Q5>Q84!w]L!$K,LA!$J+t2;!szi84!z^4vO!w^,!$L+lm!t~5!scA!$Kh&81O3!yb+!s7$6!yM-!s$/!$XgEI!s+$J!s+$K!s+$Li2S4__x!sF%Si2T4__x7!s4$Ti2U4__x8!s4$US87Q!#9m:1XQ5D!$YU$!#@B&eg02>f!#AT&J!w|$Cf4!$JG$iQ7gQ4@f9O2f3!#@`+!#?H%!$Jm&Zf5f4!st$!$K&$9O2S88Q88Q1Yf7Q3y!s@+:!#TV'1if7f8!t2$f7Q2Cf9f:O2!#Di/!s+G!$Kg=!s+$S!s+$T!s+$US89f0fC!$K~=p+02<!#?I'fBp,2WBfAfHp+025!$L&=!$Zd&!$L4'O!$K1$!$L#$!$KO}i2V2H!$ke$Vi2W2r!s2%Wi2X1q!s1$Xi2Y2H!z%%Yi2Z2H!$lM$Zi2[2H!$k$$[!sg%!s+$PO8Q7Xf1O6Q3[Q7]Q7^Q7\f1i2\2_H!yz$\!#Ir$f<f1g02?Cf1Q2d!#PG$f0O5S8:O2i2]2Hr!sU$]!s+$WO4O4i2^3A2!$ko$^i2_2A!tO%_!#;_$i2`3Hms!s9$`!t\%i2a4__rc!s4$!%+$$`i2b4Hinv!s4$bf1f0O2n211100001012!s/$0!$y#$Pi2c3Hf!tY%c!sSEd2H!''0$d!sRC!s+$1!sL'0!sL-12Q000i2e1e!u-$ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!uy%ii2j4Hsc!xB%ji2k3Hs!v$%ki2l3Hol!tR$l!$-;$Zp!%FR&FO2Q2l!%<{$Q2wQ5AQ2xQ3LQ3NO4S8;Q!%>/,ZQ3RQ3Q!%=l48;O4eQ3SO6Q!%=Z6!sl,O3S8<O4S8=eQ8=Q!%=U$3YQ8<!%<e5!sP%>eQ8>Q!%5J$!$Nx$!$N#$5gQ5fQ!$Ll+Q!$Lg-5A!$Lg,8?Q!$Lb3!$LE1!$L'+Q5nQ5oQ2YO1S8@Q!$F:'!$Ky+Q!$KU'!$KM'!$KE'!$K='!$K5'!$K,=!$J}'!$Ju'!$Jm'!$Je'!$J]'!$JU'!$JM'!$JE'!$J='!$J5'!$J,'!$I}'!$Iu'!$Im'!$Ie'!$I]&g02@Og02AXQ4>Q5qO2!%4c$!$HkY8A!#f`&Q6<Q!$:Z,!$:J,6EO9S8BQ8<Q4kQ!$9m3!s@$O4S8!&rn%6HQ!$9h1!xI%!$9H/8C!$9H$Q!$5O<Q6TQ6UQ6VQ8BO1S8D!$4e7Q6XQ6YQ8DO!$4Q'8EQ!$4:3Q!$4508B!#m7'!$3s7Q6^!tD&F!#qM'!$3i$Q6a!s@&GO!$3dH6cQ!u208EQ!$2mB!tm/!$2S7!te-!$2S%!t]:!#s@5!$290Zp!$29-!$0W:6h!u:5!$/`A!u:/!$/F7!u:-!$/F%!u:4!tL'kQ8D!$-f,8EQ!$-IB!tL/!$-/7!tL-!$-/%!tL2!vX7n!vX4!$,m'!$+346pQ8D!$'S,8EQ!$'6?6r!u+0!$&<7!u+-!$&<%!u+3!t:,!$%w>6u!t:0!$$}7!t:-!$$}%!t:0!v>7w!v>4!$$c'!#~~48EQ!#~j?6{!tr0!#}p7!tr-!#}p%!tr1!#}p06}!sx0!#|v7!sx-!#|v%!sx-!uj6!#|\0!uj$!#|\'!#zz<72!tX/!#z$574!tX-!#yH&!tX0!s`%!#y-2YO1S8!#li$!sP&S8If!#@n$!#y%=78Q8@!t=$!#x42!#wr/!t$%!#wr68I!#wr/ZQ8H!#wr&YO!#wr1Z!#wr'8H!#wr=Y!#wr,Y!#kx$8HO3!#hG%8HQ!#v|$Z!#v|,!#vb0!wS$!&<h'!#v]4!#vC0!%6^&!sT&!#tRE!sX$!#tR'!#qo/Q7K!#nB%!#p='7OQ7PQ8A!#oX+7RQ7SQ7TO6Q7U!#li/A!#li$8JQ!#w9&!#w&'!#m/$!#l2+!#w1,S8K!#s}2Cf1O2Q!#w-2S8L!#l/:A!#dz&8M!#l+07[!#kb&Q!#k]18MQ7BQ7cQ7d!sf'Q!#k++Y!#Q''Q7h!#kd&O2Q7_!#Q5,7j!s@'!#jj0i!#jL%i!#jL/Q7m!#kA'!#j</l!#iv%l!#iv/Q7q!#jv'!#iq-!#j,&!#i[+Q7t!#jC5Q!#ij+r!sP,s!sB$v!s+$xQ!#hH~!#hH%87Q!#RMG;!#RM:4!#RM~!#RMZ!s+$!#Q^$W!s+$X!s+$Y!s+$Z!s+$!#R&28J!~P$3[Q8KQ8LQ7D!wB;g02Ba!x++!yj&rO2Q4E!s4'wO!${{/!%0Q~!%0Q2fDQ4nO1Q4BfG!s0&!%7|&1!%8#4!#jI<2!#ij52!%-g12!#jT2!s@/!st>!sz&z!ss;!t#1!%/Jb!#f^'^!#f^$NQ57!#ix+20!s<%O!#b_gOQ5>Q8N!#aS3!%Kp84O6!#`yO!%:h';Q1Yf0!$+'$Z!$]{$f4!z0/!#^237f!%vY,\!#89,2!']`$+02<!s4$fJffO!#Yp$8i2m!%Ie%!#Yu$m!|r-!%&8~!%&8E!s+$mi2n2Hc!v:$n!#\[%;f1Q8:!#<U%!#\A,!sW$!#\-%!s2$!#\#%!s+$!#[w%!s+$b!#ZnGc!sLH!#[bc!tl$!#[c$!%P6$g!s+$!%NM$i!s+$j!s+$k!sp$lf0O1n200212R!sq%2!sz$!s'$i2o2b!sy%o!s+$R!$CH@B!$8+%!'I::j!%zb:!'I7Mp!%|I$!$5%2!%|y&!s_'!$81&E!$81BDf!%zWCei2p3K2!#i~$pi2q2K!|s%q!wN+0!wt9i2r2K!}M%r!wz7!sR1s3K2!%6U$s!#b,Dt3K19!s3$t!sSEu3K2!#Am$u!tUEv3K2!ur%v!sSEw3K1!v7%w!sSEx2K!u%%x!sREy2K!s~%y!sREz3K3!$ja$z!sSE{3K3!s3%{!sSE|3K2!u%%|!sSE}3K2!s3%}!sSE~3K1!y\%~!sSD303K1!y]$30!sSE13K1!x-$31!sSE23K1!s3$32!sSE32K!t#%3!sR=i343HK'pB2134i354Hlen!s[$5i366Hopw17!s6$6i374Hopw!s4$7i383H!#:\$38i392H!sM%9i3:3Hw!ts%:i3;2HK!s2$;i3<4regs!s4$<i3=3!t9'=i3>3!t$'>i3?1m!s1$?o").
Qed.

(* [comment removed for export] *)
Lemma blk_W3h : forall m opw len regs,
  KR regs -> getr regs 7 = zw opw -> getr regs 26 = zw len -> 0 < opw <= x_wnext X -> opw < 2 ^ 17 -> 0 <= len < 2 ^ 17 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x3e0)) : word) m s6p_rom)
              (mkst R (if opw <? len then ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x418)) : word)) m s6p_rom)
   /\ KR R /\ getr R 1 = zw (WB + (x_wnext X - opw)) /\ (opw < len -> getr R 25 = zw opw)
   /\ (forall r, reg_in r [1; 21; 25]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_4p ()) [] "#+9&p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Ag006bS1Bp,1sO1g008>S1C!s4+9[S1Dg00:iS1Eg00<8S1Fp,1Sg00=H!sM%O4S1GQ1DQ1EQ!sC+>d!sC,Hf0O<S1Ig00@AS1JQ!uw$@[S1Kf1g00A]S1LQ1>g00B@S1MQ1<!s%$!ub&NO1S1Og00B^S1Pg00C:S1QQ1>Q1OO2dO3O2g00C]S1Rf3O1O3Q!t1$Q1Kf2Q!t#$Q1M!v[$<!s+'!t$&SO1S1T!s2%UQ1PQ!s}&U!s}&Q!sx'g00DbS1Vg00E=S1Wg00EYS1Xf5O2S1Yg013lS1Zf5g00MdQ1AO1S1[O2O2Q1Wf6g00F7S1\!tV'!tM&]Q!ub&!y?$^O1S1_O2S1`O2S1aQ1VQ1ZQ1Xf6O2Q1aO2f5Q!xRBQ1AQ!x:'Q!x5'Q1GQ1Hf6O<!sy$!v:'7!v:']Q1PO3S1b!ug$!t-$!vd%!sS7!u7%!z=$cO1!s`&d!s`'ZP!s`C!w9$e!s`+f!s`&1S!s_@<Q!xt%g!s_+h!s_$g00FTS1i!u}$g00G1!wB$O2O1S1j!sw>6!so+k!so$Q!sj$P0g00HH!sj-l!uDAcO1S1m!sr+n!sr3I^!sr-o!uWA2!uZ&pO1!sw+q!u\'K4!so%1S1r!taAg!se-s!se'LL!se+t!tTAgO1S1uO1S1v!sk&w!uK&[O1S1x!sd>!{+$y!s\&z!y%'WB!xHC4O1S1{!u'+|!t>&GO1S1}!ucA{O1S1~!sa'20!sa&HO1S2!zGB<!{+%22O1S23!si+4!vQ'O<S25g00OZS26g00PbS27g00QNS28!}y$!|x+O3Q!s9&!xW$29!uf@!t@%:!t@+;!u'%25Q26Q27!sq'!}u+!t+3<!vlA{O1S2=!t++>!zQ,1S!ur'2!ux'!s%2T!#:$$!s$2!tD$?!vlAeO1S2@!tD+A!tD'!{r%WBg00Qlg00S>S2BQ1[!s^$!uI&O2!s4/S2C!t9>!uO,D!vU&!v9&1S2E!s^>S!s^+F!ti&MQ!|x%S2GO3!uN<!}C-2H!s`&]O1S2IO3O2!s$Cg00S[S2JQ1?!s%$Vg00T5S2Kg00U9S2Lg00VAS2Mp,2fxf9!tJ$9!wl7!s//!s>+2Q2!{%$N!wo%S2O!s/'P!x11S2Q!u:&Rf<g00WCS2SO5Q!tG'0g00\ZS2T!#=0$]:S2Uf;f:O2!t`7!tZ'!t45V!t4&W!s]=!s2-!t}'!sl3X!sl&Yn010!s#$20000f<Q2SO5!xS&I!xY00!w|-!~&,ZO2S2[!#78'WBQ!z:$f;!wd$!~~'W!u`'!ss'1!|_1e!td%\!s{&]O2S2^Q1Rf<O1O3!#C<$Q10Q1>O1S2_Q1JQ2Tg01Y_S2`!vy$ajS2aQ2_Q2ZQ!s/%!t/0cO1S2b!u++c!sJ&2]g00bJS2dQ2_O1S2eO3O3O3S2fO2g01^=S2gO3S2h!u1,2f1O2S2iQ1Kf;f1O2!to'i201rpB1120!z['i211RpB0121O2f6!sk,9Q!#>I?:Q!#>-?:Q!#=k>:Q!#=P$j!s>5kO2Q!#<^3:Q!#<C$o!s>5qO2Q!#;S3:Q!#;;$t!s>5wO2Q!#:^3:Q!#:H?:Q!#:,$!#9}2:Q20O2Q!#9Z3:Q24O2Q!#8P3:Q2;O2Q!#7b3:Q2>O2Q!#6\3:Q2AO2Q!#5a3:Q2DO2Q!#5A3:Q2FO2Q!#4y0:Q2HO2Q!#4YH!su0;!xQA;!xQ@;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQA;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ:;!xQ7;!xQMQ!#9},Q2KQ2L!#8M'=Q2Rf@Q!#8a0Q2TQ1:Q2Uf?f!u7$WQ!#783@!#789!#6s6?!tU$!#6s+!s|%!sV&^Q1Rf@!#6N,2_Q!#5-'!#4}$?!#4}-!#4x0!#4s'0!v8,=!{%A>!{%@>!{%:>!{%:>!{%:>!{%:>!{%:>!{%:>!{%A>!{%:>!{%:>!{%:>!{%:>!{%:>!{%:>!{%:>!{%7>!{%N!ss/?!x0@?!x0:?!x0:?!x0:?!x0:?!x0:?!x0:?!x0A?!x0:?!x0:?!x0:?!x0:?!x0:?!x0:?!x0:?!x07?!x0K!#41=AQ2RfD!#41;CfBO!#418D!#41MC!tU$!#41+!s|%!sV&^Q1RfD!#41?C!#B<$j!#44LA!zc@B!zc:B!zc:B!zc:B!zc:B!zc:B!zc:B!zcAB!zc:B!zc:B!zc:B!zc:B!zc:B!zc:B!zc:B!zc7B!zcL!sq/C!wh:C!wh:C!wh:C!wh:C!wh:C!wh:C!whAC!wh:C!wh:C!wh:C!wh:C!wh:C!wh:C!wh:C!wh7C!whI!#3K=EQ2RfH!#3K;Gf!tC$!#3K5H!#3KMG!tU$!#3K+!s|%!sV&^Q1RfH!#3K?G!#@VPE!z@:F!z@:F!z@:F!z@:F!z@:F!z@:F!z@AF!z@:F!z@:F!z@:F!z@:F!z@:F!z@:F!z@:F!z@7F!z@J!so/G!wN:G!wN:G!wN:G!wN:G!wN:G!wNAG!wN:G!wN:G!wN:G!wN:G!wN:G!wN:G!wN:G!wN7G!wNG!~f>IQ2RfL!~f<KfJO!~f9L!~fNK!tU$!~f,!s|%!sV&!~f$L!~f@K!~fQI!y~:J!y~:J!y~:J!y~:J!y~:J!y~AJ!y~:J!y~:J!y~:J!y~:J!y~:J!y~:J!y~:J!y~7J!y~H!sm/K!w4:K!w4:K!w4:K!w4:K!w4AK!w4:K!w4:K!w4:K!w4:K!w4:K!w4:K!w4:K!w47K!w4E!~2>MQ2RfP!~2<OfNO!~29P!~2NO!tU$!~2,!s|%!sV&!~2$P!~2@O!~2QM!yd:N!yd:N!yd:N!yd:N!ydAN!yd:N!yd:N!yd:N!yd:N!yd:N!yd:N!yd:N!yd7N!ydF!sk/O!vr:O!vr:O!vr:O!vrAO!vr:O!vr:O!vr:O!vr:O!vr:O!vr:O!vr:O!vr7O!vrC!}V>QQ2RfT!}V<SfRO!}V9T!}VNS!tU$!}V,!s|%!sV&!}V$T!}V@S!}VQQ!yJ:R!yJ:R!yJ:R!yJAR!yJ:R!yJ:R!yJ:R!yJ:R!yJ:R!yJ:R!yJ:R!yJ7R!yJD!si/S!vX:S!vX:S!vXAS!vX:S!vX:S!vX:S!vX:S!vX:S!vX:S!vX:S!vX7S!vXA!|z>UQ2RfX!|z<WfVO!|z9X!|zNW!tU$!|z,!s|%!sV&!|z$X!|z@W!|zQU!y0:V!y0:V!y0AV!y0:V!y0:V!y0:V!y0:V!y0:V!y0:V!y0:V!y07V!y0B!sg/W!v>:W!v>AW!v>:W!v>:W!v>:W!v>:W!v>:W!v>:W!v>:W!v>7W!v>?!|F>YQ2Rf\!|F<[fZO!|F9\!|FN[!tU$!|F,!s|%!sV&!|F$\!|F@[!|FQY!xn:Z!xnAZ!xn:Z!xn:Z!xn:Z!xn:Z!xn:Z!xn:Z!xn:Z!xn7Z!xn@!se/[!u|A[!u|:[!u|:[!u|:[!u|:[!u|:[!u|:[!u|:[!u|7[!u|=!{j>]Q2Rf`!{j<_f^O!{j9`!{jN_O!{j1!s|%!sV&!{j$`!{j@_!{jQ]!xTA^!xT:^!xT:^!xT:^!xT:^!xT:^!xT:^!xT:^!xT7^!xT>!sc/_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[7_!u[;!{/>aQ2Rfd!{/<cfbO!{/9d!{/NcO!{/1!s|%!sV&!{/$d!{/@c!{/Qa!x3:b!x3:b!x3:b!x3:b!x3:b!x3:b!x3:b!x37b!x3<!sa/c!uA:c!uA:c!uA:c!uA:c!uA:c!uA:c!uA7c!uA9!zL>eQ2Rfh!zL<gffO!zL9h!zLNg!zL2!s|%!sV&!zL$h!zL@g!zLQe!wq:f!wq:f!wq:f!wq:f!wq:f!wq:f!wq7f!wq:!s_/g!u#:g!u#:g!u#:g!u#:g!u#:g!u#7g!u#7!yp>iQ2Rfl!yp<kfjO!yp9l!ypNk!yp2!s|%!sV&!yp$l!yp@k!ypQi!wW:j!wW:j!wW:j!wW:j!wW:j!wW7j!wW8!s]/k!te:k!te:k!te:k!te:k!te7k!te5!y<>mQ2Rfp!y<<ofn!y<:p!y<No!y<2!s|%!y</p!y<@o!y<Qm!w=:n!w=:n!w=:n!w=:n!w=7n!w=6!s[/o!tK:o!tK:o!tK:o!tK7o!tK3!x`>qQ2Rft!x`<sfr!x`:t!x`Ns!x`2!s|%!x`/t!x`@s!x`Qq!v{:r!v{:r!v{:r!v{7r!v{4!sY/s!t1:s!t1:s!t17s!t11!x+>uQ2Rfx!x+<wfv!x+:x!x+Nw!x+2!s|%!x+/x!x+@w!x+Qu!va:v!va:v!va7v!va2!sW/w!so:w!so7w!so/!wP>yQ2Rf|!wP<{fz!wP:|!wPN{!wP2!s|%!wP/|!wP@{!wPQy!vG:z!vG7z!vG0!sU/{!sU7{!sU,!vt>}Q2Rp+01A!vw;p+01@f~!vz9!s`,!v}H!sr$!w$1!t,,!w'-!s}$!w-?!s\%!w1P}!vB7~!vB,g01dBp+01!s'$AO2g01ddS2k!ts&!s='Q1Z!s0$!s:$O2!v@&!sD'O3!s7&C!sF&S2lQ2TQ!sm+D!sC$!sm+!sM$D!{^?p+01E!wk&!$A%8f!wa<!$@}Jg00Z@S2m!$t6$p+01G!wl5Gp+01F!wo5H!woC!$A?F1!t3&E!v-&g00]WS2ng00^8S2og00_AS2pQ2L!sy$g00`HS2q!sU$g00aMS2rQ1;Q2aQ1;!tx$!s1,E!s1%Q!uW'!s@&!us%dQ1;O1!$k6$sO3O3g00bjS2t!s0$d2S2ug00e6S2vO4S2wO3S2xg00f;S2yQ2gg01eHS2zg00hVS2{g00i_S2|Q!s%~|g00j>S2}!$np$~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NQ2{Q2|Q!s4%OO1S3PO4S3QQ2dQ2oO1f0Q1Wg00kfS3RQ2wQ3NO2S3SQ!s4&PO2S3TO2eQ!xk,!s?$QO4eg00lkQ2oQ2xO2S3UO6g00mLS3V!sQ/2aQ2oQ!tA,O3S3WO4S3XeQ3Xg00nTS3Y!sm$!t1'HQ!yq%EQ!yl2G!yw0!yF$Q2tO3Q2uQ!y7$3ZO3S3[Q3Wf0O4Q!tX+HQ3ZQ!tE%\eQ3\g00ocS3]!#4:'!sy%!$s6%OQ1PO3O2S3!|t0!#8C-!sV0U!sV+_!sV&G!u^%`!sY6wO2S3aQ1R!{w+!sR%b!sR6zO2S3c!#f0-S3dg010>S3eO2S3fO2S3gO2!}?$Q3]Q3`Q3gp+01C!s4$bQ3ff[!s1$dQ3efWQ1PO4!s$%!t>,!u]$!xa$q!vy&!w=1H!wH0!w=7h!yO$!vC1!v'$Q3RQ3h!y_$!sD2a!sD,!zc&!z^$iO1S3j!sT4c!sT4!sO$kO1S3l!sT&3e!#5/&S3meQ3meg010ZQ3h!uL&ag011cS3nQ1;g012CS3oO2S3pg013LS3qQ1;Q3oQ1OQ3NO4Q2aQ3pQ!s=,UQ3P!s=6vQ3j!s=6yQ3lO4Q2dQ3p!#59$O3O3S3rO3S3seS3tQ3sQ3]!u\$ZQ1Xp+01IO2S3u!#75%IQ1`O2S3v!#?W%!sN-HO2S3w!sN&H!sN&!}=$y!sQ/!yz,2S3zQ1W!#7++1\Q1]Q1vO2S3{O2S3|O2S3}!t70!z4$2S3~Q1W!#7W$!s\&!$|@$uO1S40O1S41O2S42O2S43O2S44!wR$S45O2S46O2!z?$uQ3vg014HS47Q1]Q!s[%8Q1WQ1XQ1]O2S49!u,&41O2!s?&42O2!#:[$S4:!s/';!sN&!s\%<Q3eg0150S4=!t$%f1O3pB0000i222HapB0122S4>Q!sS$!t4'!t%+pB1!sF$?Q!tj%1MQ17O1S4@O2S4AQ!tg,@!tg+!v%%!sH%BO2S4C!tl'D!s/'E!t=&!te&@!te,!t_'F!t_1!sn$G!tb1H!tb'_O2S4I!tZ,1_!tZ,`!vC,J!s/'K!tL01_!tL5L!tL0!sk,!tI'M!v,-8O1S4NO2S4O!v,-N!v,3!sH$P!t\,Q!s/'R!v&1N!t\5S!v&1P!t\3T!t\'vO2S4U!v#-v!tT+3{!tI,V!s/'W!v#1v!tI5X!tI0!sk,!tI'Y!tI'!%8;&2S4Z!tO-!s=+!v'0!sT/[!tf,\!s/']!tf1!sT&!tl5^!v71[!tl3_!tl'B!t>,`!tl-B!tl9!sT-a!tl,b!s/'c!tl1B!tl;d!tl1a!tl3e!tl%g015TS4f!tC,g!y^-f!tq8!sT/h!tq,i!s/'j!yj1f!tq;k!tq1h!tq3lf1g016mS4mg017GS4ng017mS4oQ!#3l%O2Q49eS4pO1S4qQ4if4Q!s3%rQ4bf7!s3&sQ4\f:!s3&tQ4Vf=!s3&uQ4Qf@!s3&vQ4JfC!s3&wQ4DfF!s3&xQ4:p-0Q1;Q2dg018NS4yO1g019:S4zQ!s3'ZS4{Q1;f!v:$|g01:8S4}Q1;!sE$:VS4~g01;:S50!s;';eS51g01<DS52Q52g01<dS53g01=DS54Q!sQ&Q51Q!sG$Q!sB%hS55!sB:>LS56!#<<$?7S57Q1;Q1XO2S58g01?ZS59g01@AS5:!sA$3O2S5;O4g01@dS5<O7g01ADS5=!t/7f3O6S5>!sK%hS5?Q52O1Q!t\9Q!tW$Q!tG$BJS5@Q5;O4Q5<O7S5AO8g01C1!s_,!tX$Bg01CSf0f2Q4mQ2Tg00gDS5CO2S5DQ!%8p&DEf0f2O2Q5CO3dg01E1!u^%f1O3O4S5Ei234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!z]$6i274__p!s4%7!xj&1V!{o%f0O2f!{}$Z!t?%2S5F!z{-6!s+$7f0!#R0%b!#>0,!s6$p+01\O3i287__arith!tR$8i297__sat80!s7$9i2:!s7%78!s7$:i2;!s7&6!s7$;i2<!s7&4!s7$<i2=!s7&2!s7$=i2>!s7&!s{%>i2?!s7%6!s{%?i2@!s7&!s{%@i2A!s7&5!s7$A!s='B!s=&7!s7$B!se'C!s=&9!s7$C!t5'D!tF&1!s7$D!t]'E!s=&3!s7$E!u,'F!s=&!tA%F!s+$;i2G!s=&!tA%G!s+$:i2H!s=&!tA%H!s+$9p+01BO4Q3]Q3yQ46!s/$wQ3xQ48Q4;Q4>Q4?Q4AQ4EQ4FQ4HQ4IQ4KQ4LQ4MQ4OQ4RQ4SQ4TQ4UQ4WQ4XQ4YQ4ZQ4]Q4^Q4_Q4`Q4cQ4dQ4eQ4gQ4jQ4kQ4lQ4qQ4iQ4rQ4bQ4sQ4\Q4tQ4VQ4uQ4QQ4vQ4JQ4wQ4DQ!#3S0Q4yO1Q!#3I%Q4|Q!#35%Q4~!|^9!~o8Q5AQ5>O7Q!}D+AO8Q5BQ5!v|%!w0%!y7%5!{G%!{?4Z!{?&S5G!{B$!{8;Wp+01a!#?~$+01ap+01ZO!t0%!yf%!wY%:!x/%!xL%!s+$=!s+$>!s+$?!s+$@!s+$A!s2-B!sD-C!sV-D!sh-E!sz-!y=&!s+$!y2&!s+$!y#&!xf~!xf~!xfN>!#6wA;Q59g01EPS5H!s7$!#8\$]O2S5IQ11Q1^O1O3!#7:'J!y[/J!y[Rf1Q1Wf0!y2$O2Q1Wf1!#F>2!#5q-!#ML%a!y_~!y_l!#3[%}Q45!s/$zQ3|p,7Hwnext0!s0+1!sN%44Q3e!sN$~Q43p,3HW0!zI~!zIX!wy$!s%-2aQ4yg01gTS5Kg01h@S5L!#?+$hiS5M!sJ$~O2Q!s<$Q!s7&|Q2}O1O2!s6'}O2S5N!#aj$1iRS5OO2!{U'O3Q!#Ab+j>S5P!so$P!t3%j\S5Q!{-$f5!s;%Q!s63!#B;$5O2S5Rf5!sE'!#Y/$f1Q!sv-!sW03O2f2!sT,!su24O2!sr1!s41!}OD!#A-@Q5@Q!#BE$23O2!|u&!|p+!szdb!szu1^!szhg01k:S5SQ!#44%!t&%{O2S5TO3Q59Q!#4?%IQ11Q40O1O3S5U!uDnT!sr3!#6$DQ!tO+O8!s$'!#5X@i2I4__x!#k|$Ii2J4__x3!s4$Ji2K4__x4!s4$Ki2L4__x!s^%!|Q$!s%0ZQ1Xf4O2S5VQ!s%%1WQ1if3f4O2Q42!#ED'5!#6X$5!#Xw0!s+;!#6p&I!s+$J!s+$K!s+$Lf0!%oL,!%o^&!#Nm&g01k]!x5%m0!#F:',2WBp,:Hdistbits0p,9Hlen!s2&6H!s/&3HW1p,4HWN0O!#6E$!#7w~!#7wZ!#eL1!#A:%g01F3S5W!#eN%G!#eN2I!#eY/!#eN55XQ3MO2S5Y!#S?$5Y!#;W'!#a:,5WQ5XQ3OO2S5Z!sO&Z!sO>iO2S5[!sO&[Q3{!sO;kO2S5\!sO&\!y<$O2!#e]-5]eQ5]eg01G8Q5XQ2aQ3ng01HBS5^Q1;O2S5_Q3qQ!s4$Q3MQ1`!#dx$!s=0O!s=9iQ3{!s=6kQ42!#eN$5_O1S5`!#eQ'5aO2S5beS5cQ5bQ1PQ3eeQ3eeg01Ha!wL&H!wL3J!wW0!wL5Q5`O2S5deS5eQ5dQ1Pg01Ik!#n8%L!s}&I!s}3K!t00!s}62d!vK%K5S5fQ2TO2O1S5gO4S5heS5iQ5hg01L<S5jp,2fxQ2Lg01MIS5kQ37Q2aQ2TQ2gQ2dQ2T!#5J$lg01NUS5mQ3rQ5aQ5g!uW2L!tn0!tc$S5nQ2t!td%Q2Q!%gY%2Q!%|v&9Q2QO2dO3S5op+01MQ2Sg01O^S5pg00j]S5qQ2VO1S5r!xo$oQ2{Q2}!#xW$3og01nKQ3lg01oTQ4@g020]Q3j!#t9$5s!y_%t!sa-~O1S5u!s7,30O1S5v!s7-1O1S5w!s7-!vY$x!s7-3O1S5y!s7&3N!s/'l!sI-6O1S5z!s7-7O1S5{!s7-8O1S5|!s7-9O1S5}!s7-:O1S5~!s7-;O1S60!s7-<O1S61!s7-=O1S62!s7->O1S63!s7-?O1S64!s7-@O1S65!s7-AO1S66!s7%g02@Og02AXQ4@Q5sO2!#i&$67!sW-CO1S68!s7-DO1S69!s7-EO1S6:!s7&!vO,P!sI-HO!u>/I!s40J!s40K!s4+3j!{N$o!#p/+!z2$6;!s5/!s$KS6<!#^s$PhS6=O1Q2|Q3kO1S6>Q!#3+2M!%o\3!s%88!%ob6O1S6!wK$@!#4[7!s=8i!t>I!s%'6?!tG9!tM'AO1!#5Q7!t3P!s%Y6!yt$B!tn?!s$ES6C!u872}!u8&!sE$1S6D!sJ6!#J#$Q!sB8~!s=830!s=9!sk932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=%!#?v+!s$cS6EQ2dQ5fO1!#>k$Q5fQ5fO2O1S6F!sA2!s%&oQ1;O2Q5^O2Q3o!sQ%GO9S6HQ3WQ4m!#?Y$QoS6IQ4z!$1#$2S6JQ3qQ!s9,Q!sU$O4S6KO2Q1JQ6Jg01S9S6LQ2LQ!#?g$5CQ5lQ5mg01T;Q2Q!#?Z$g01U!#NL$nO2Q5gO5S6M!$2:'8Q6KO3dQ5Dg01UhS6NQ10f0O1Q10f1O1Q1!$+@$0f2O1f1f0!$>M%;g01VFS6Of3f2O2Q!s/$1O2O3S6P!#Kh$!sN%Q6O!%|l$!s/%0O2!sh&0f3O1!sA$!$;1%S6QQ6P!sB&4O1!t$$!sB&g01W0f2!tO%f0n20!$=S&12!s-%0i2M2b!#Nj$Mi2N2b!#lN$Ni2O1n!s1$OS6RQ!uW46QpB112M!s+$N!s+$OS6Sf0Q19Q2RQ1RQ2QO1S6TQ4mQ1;Q2Q!wI%!uR$!sK%!uT$Q19Q6TO2O3dO4i2P1!#KT$PS6Uf4f3!u4&L!$@I-g01WTS6V!#F1%K!#F12MQ!#DW-!#KV56Wg01XZS6XQ6HO1S6Y!wh%VQ!&&O&Q!&&J$1ZgS6Zg01\0Q3rg01]9O2S6[Q6YO2O2Q2gO3S6\Q!$?r1M!xB']!#Q+,0!u0%^]S6^!#HC%NQ6WQ6HO4!$Bk4KQ!#E}$NQ2SO5S6_!$Bn,!$3%$!u;$_bS6`!u;&aO2O1g01`eS6bQ6W!se$g01amS6c!sJ&dO3!$C4%!$AQ0!$DH/!vx+L!vx3N!w'0!vx7eQ!vk0!v:5N!v:'f!v:2Q!v5+OQ6e!v5:L!$Ez%O!v5&g!v55eQ!v$%Q6bQ6e!sv&!un9!$G6@M!t:&!%Ii$S6h!$G9-W!s@,!$K[E!$Fs-!%J41!s9$!v7$O!$Fs3!%J=?!s_$!$Fs:S6iO!$Kg/!xG1N!xG3P!s1,O!xG9j!xGCP!xG'k!xG<QQ6j!xG:N!w3&Q!w3&l!xG5j!xG/j!sv&!xG3!u]0O!u]3Q!uh0!u]7mQ6Yf1!u]51K!#7P$!uc&Q!uc'n!uc<RQ6m!uc:O!uc&R!uc&o!uc+1!uc'm!uc/m!sv&!uc1!z|AQ!t2&!%G7$S6p!z|4T!z|WS!z|5S!tl$!z|5T!z|C!%Gf;S6q!z|0!x?+Q!x?3S!s1,R!x?9rQ6Yf3!x?86!x?-T!x?'s!x?<U!tS&R!tS3T!t^0!tS7t!xw:R!wk&U!wk&u!wk+4!xw't!xw/t!sS%!xw3!uQ57!uQ-U!uQ'v!uQ<!v~'S!uQ3U!u\0!uQ7w!uQ:S!uQ&V!uQ&x!uQ+5!uQ'w!uQ/w!sS%!uQ0!{HAU!t0&!%E]$S6y!{H4X!{HWW!{H5!s'$V!{H5X!{HCWf1O2S6z!{K9{!{K0!x029!#D+$zO3S6|!x#<Y!x#&V!x#3X!s1,W!x#9}!x#:V!vu&Y!vu&~!vu+8!x#'}!x#/}!sS%!x#1!tr/Z!tr&W!tr3Y!t}0!tr670!tr:W!tr&Z!tr%71!tr+9!tr&70!tr-70!sS%!tr-!yqAY!t-&!%C0$S72!yq4\!yqW[!yq5[!th$!yq5\!yqC!%C_;S73!#6;0!wN'\!wN&Y!wN3[!s1,Z!wN94!wN:Z!vF&]!vF&!$al+<Q!$Sq-Z!tA3\!tL0!tA76!x-/6!t3%!x-0!tZ3[!tZ&^!tZ&7!tZ+=Q1R!#fY$78!sH,O3S79f0i2Q1x!vM$Q!sz&!s`3!u<+[!u<3]!uG0!u<7:Q5r!u<+:!tK&dQ6=O1O3S7;!uD<\!uD&_!uD&<!tb+>Q!u<%!s@%!xp'ef0O1Q79Q6RQ!#NE'WQ78!#N=&V!#N=2W!#N='78!#N=%!#N8$!#42&!#j_$V!#j_,VO2dO3Q78O3g01c1S7=Q1:Q78!zX$!u93^!u9&a!u9&>!u9+@f0!s?,O3i2R1b!wI$RS7?f1Q2Wf0O6!sx5]!sx&!%Dk$S7@!sx+?!}M&!%E,&g01cOS7A!~B>_!ss&b!ss&B!~B4b!~BWaO2S7CO2S7DO1S7E!~K/a!tq$O2S7F!~N3b!~NCaf1O2S7G!~Q9H!~Q'f@Q3]!{/'!w8-!uI&a!uI/!&l'\@O<S7!v0-1Kf@Q2ZO2!v7>!un$J!#5V2`!wQ$!#5V'1KfAQ2]!so$!vl%!v591KfB!#@q,`!#5c8S7KO2S7Lf0Q3]Q7IQ7Kg021fS7M!uq[p+01^f@Q2fQ5Dp+01Wf8OAg0238S7N!v&+!&[F2!&r%&!&b7&dO3Q2_eS7OO2S7P!#3m/^!#3m2`!s1,_!#3m8Qg023VS7RQ6<Q7!#Pp%!wR-g024[S7SQ7JQ4B!sE%S7Tf!sS$1S7UQ4m!~$$TO2S7VO!&Yu&7PQ7TO3S7WQ!uS+A!uS&2\!uN,2\!uI-XO2S7Y!uI0_!uI3a!uT0!#yL5!uA&X!uA+!x|&f=Q7XO1!t~&!y;,2!u&,Y!yR/Q!$is,fB!zb$S7Z!ze>bO2S7[O2S7\O1S7]!zk/bp!~?'^!s{,C!zn/c!zn,S7_!zq3D!zq-b!zq5S7`O2Q!#6R$!to-7SQ7[!$^r$7!tK$bO1!sI$JQ1:!#R}$!uB:cO2S7c!}%%!#6^$g025;S7dQ1;!t4'RQ7bQ7\!#8v%1!$bZ%Q1RO2S7eg025XS7f!tQ'g01ci!#9?%4BQ1XO3S7gO1S7!u^%;Q7cQ1ig0269S7iQ4Bg026VS7jQ7c!z:&!uH$!s3%S7k!u|,g0273S7l!sC'Q4C!wB$ZQ1XQ7S!uT3dO2S7m!sm&nO2Q1WQ7n!t2&!sx,ZS7oQ!sN&Q1W!u+&2S7p!xG%Q4B!t'6eO2S7q!t'&rO2Q1ZQ7r!s`$!t'-8AS7sQ!sN&Q7g!uy'j!su3fO2S7t!su&u!vU$!sk,gS7vQ!sD&!sk-!tb4gO2S7w!sk&xQ7w!#5q'7jQ!s?&!s`9hO2!sD'f5Q4mQ4nQ!$[:$!wX&4CeO1S7yQ1VQ5G!$EJ$!sA%S7z!$BF~kQ4lQ!$7`2!$Aw129MS7{!$A\$g02:9S7|!s1&b!sM$!&t>&S7}!$Al%34O2S7~O3Q5NO3Q5K!sd+;C!s-&!tE%MQ6B!$BL$NO3S80!$Bj/36!$B{135O2S81!s4'3O2!#oI$Q5O!ve$!u#$Q!tz'Q7~!tM1Q!t-37!t-+!uH$Q7}Q81O3!se-!sN%0!t7'!t9-!$D0&!$D2+!$C55!$C|08!$C#%7O2O4f4!sD'Rf8!$C4/2!s]4!$D048O2!s\/!sh1!$Dj-!sj&3!sz:!st%6!st1!$99%!$O#Y!$BuK!'-y%2S8!$B}+!sc?82!$BC217O1O3S8!$OT&!$BED!s=9g02<U!uDU83g02=9S84Q58!tQ'6!$B|Gg02=`!u?$!v&%<!v&+5!s9'4O2S86O3S87Q84Q5S!s]%>C!tI%!$GW&NO2O3Q82!$RQ'O8!$EBC!x$Z9Q86!wpI6Q5@Q85!w]L!$J>L@!$K:u:!szi85!z^4uO!$W1+!$L>lm!t~5!scA!$Kz&8!yA$4!s7-7!yM-!s$/!$XtEI!s+$J!s+$K!s+$Li2S4__x!sF%Si2T4__x7!s4$Ti2U4__x8!s4$US88Q!#9m:1VQ5F!$Yb$!#@?&gg02>!#t`%!#=6%2Bf4!$JY$iQ7iQ4Bf9O2f3!#@]+Q1VQ1YQ1Zf5f4O!$K5+9O2S89Q89Q1Wf7Q3{!s@+!&~6&;Q1if7f8!t'$f7Q2Bf9f:O2!#D_/!s+G!$Kr=!s+$S!s+$T!s+$US8:f0fC!$L1=p+02!%:?+fBp,2WBfAfHp+025!$L5=!$Zj&!$L?'O!$K<$!$L2$!$KZ}i2V2H!$kk$Vi2W2r!s2%Wi2X1q!s1$Xi2Y2H!yz%Yi2Z2H!$lS$Zi2[2H!$k-$[!sg%!s+$PO8Q7Zf1O6Q3]Q7_Q7`Q7^f1i2\2_H!ys$\!#In$f<f1g02?CS8;f1Q2f!#PC$f0O5O2i2]2Hr!sU$]!s+$WO4O4i2^3A2!$ku$^i2_2A!tO%_!#;X$i2`3Hms!s9$`!t\%i2a4__rc!s4$!%+-$`i2b4Hinv!s4$bf1f0O2n211100001012!s/$0!$y,$Pi2c3Hf!tY%c!sSEd2H!'',$d!sRC!s+$1!sL'0!sL-12Q000i2e1e!u-$ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!uy%ii2j4Hsc!xB%ji2k3Hs!v$%ki2l3Hol!tR$l!$-7$Zp!%FX&EO2Q2n!%=%$Q2yQ5CQ2zQ3NQ3PO4S8<Q!%>5,ZQ3TQ3S!%=r48<O4eQ3UO6Q!%=`6!sl,O3S8=O4S8>eQ8>Q!%=[$3[Q8=!%<k5!sP%?eQ8?Q!%5P$!$O'$!$N2$5iQ5hQ!$Lw+Q!$Lr-5C!$Lr,8@Q!$Lm3!$LP1!$L6+Q5pQ5qQ2XO1S8AQ!$F?'!$L++Q!$K`'!$KX'!$KP'!$KH'!$K@'!$K8=!$K0'!$K$'!$Jx'!$Jp'!$Jh'!$J`'!$JX'!$JP'!$JH'!$J@'!$J8'!$J0&Q!$Iq'!$Ii'!$Ia'!$IY'2{Q3FO1Q!$HXY8B!#fM&Q6>Q!$:G,!$:7,6GO9S8CQ8=Q4mQ!$9Z3!s@$O4S8D!#8L$6JQ!$9U1!x:%!$95/8D!$95$Q!$5<<Q6VQ6WQ6XQ8CO1S8E!$4R7Q6ZQ6[Q8EO!$4>'8FQ!$4#3Q!$3z08C!#l|'!$3`7Q6`!tD&G!#s-'!$3V$Q6c!s@&HO!$3QH6eQ!u208FQ!$2ZB!tm/!$2@7!te-!$2@%!t]:!#s,5!$1~0Yp!$1~-!$0D:6j!u:5!$/MA!u:/!$/37!u:-!$/3%!u:4!tL'mQ8E!$-S,8FQ!$-6B!tL/!$,t7!tL-!$,t%!tL2!vX7p!vX4!$,Z'!$'x46rQ8E!$'@,8FQ!$&{?6t!u+0!$&%7!u+-!$&%%!u+3!t:,!$%d>6w!t:0!$$j7!t:-!$$j%!t:0!v>7y!v>4!$$P'!#~k48FQ!#~W?6}!tr0!#}]7!tr-!#}]%!tr1!#}]070!sx/!#|c8!sx,!#|c&!sx-!uj6!#|I0!uj$!#|I'!#zg<74!tX0!#ym476!tX/!#y5%!tX0!s`%!#xs2XO1S8Ip!#xs-8Jf!#@_$!#xn=7:Q8A!t=$!#wy2!#w_/!t$%!#w_68J!#w_/YQ8I!#w_&XO!#w_1Y!#w_'8I!#w_=X!#w_,X!#ke$8IO3!#h-%8IQ!#vi$Y!#vi,!#vO0!wS$!&<V'!#vJ4!#v00!sT$!#v0'!#t?F!sX$!#t?'!#q\/Q!#qWe!'Ki02cQ!'K8$S8K!#qp-!#o>%!#q9'7QQ7RQ8B!#pT+7TQ7UQ7VO6Q7W!#me/A!#me$8LQ!#x5&!#w~'!#n'$!#m-+!#x,,S8M!#x00jQ!#w|2S8N!#lw:C!#em&8O!#lt07]!#lR&Q!#lM18OQ7DQ7eQ7f!sf'Q!#kt+[!#Qv'Q7j!#lT&O2Q7a!#R$,7l!s@'!#kZ0k!#k<%k!#k</Q7o!#l1'!#k+/n!#jf%n!#jf/Q7s!#kf'!#ja-!#ju&!#jK+Q7v!#k35S!#jZ+t!sP,u!sB$x!s+$yQ!#i;~!#i;%88Q!#SGG:!#SG:4!#SG~!#SGZ!s+$!#RX$W!s+$X!s+$Y!s+$Z!s+$!#R|28Lf0!#R|$8MQ8NQ7F!wBkg02Ba!#oB2nO2S8P!yA&!zU$8PO2Q4G!#s?:20!#ot%O!$~'/!%1|Ff8Q4pO1Q4\f;!s0&Vf>!s0&QfA!s0&JfD!s0&DfG!s0&!%9_&1!%9b4!#kw<2!#k@52!%0J12!#l&2!s@/!st>!sz&|!ss;!t#1!%1,b!#h4'^!#h4$QQ59!#kN,~!s<%R!#d5gRQ5@Q8Q!#c%3!%MS84O6!#bOO!%<K';Q1Wf0!#}i$Z!$_T$f4!yh/!#_g37f!%x9,\!#8n,2!'_c$+02;!s4$fJffO!#[M$8i2m!%KH%!#[R$m!}U-!}g%!}y%!u2%!~E%!%'x~!%'x,!s+$mi2n2Hc!v:$n!#^8%;f1Q8!s'$K!#^3-!sJ$!#^,,!sf$!#]r%!s2$!#]k%!s+$!#]c%!s+$b!#\ZGc!sLH!#]Nc!tl$!#]O$!%R$$g!s+$!%P?$i!s+$j!s+$k!sp$lf0O1n200212R!sq%2!sz$!s'$i2o2b!sy%o!s+$R!$E0@A!$9l%!'J{:l!%|T:!'JxMp!%~;$!$6i2!%~k&!s_'!$9q&D!$9qBCf!%|ICei2p3K2!#kc$pi2q2K!}&%q!wN+0!wt9i2r2K!}\%r!wz7!sR1s3K2!%8L$s!#cqDt3K19!s3$t!sSEu3K2!#B_$u!tUEv3K2!ur%v!sSEw3K1!v7%w!sSEx2K!u%%x!sREy2K!s~%y!sREz3K3!$lI$z!sSE{3K3!s3%{!sSE|3K2!u%%|!sSE}3K2!s3%}!sSE~3K1!y\%~!sSD303K1!y]$30!sSE13K1!x-$31!sSE23K1!s3$32!sSE32K!t#%3!sR=i343HK'pB2134i354Hlen!s[$5i366Hopw17!s6$6i374Hopw!s4$7i383H!#:k$38i392H!sM%9i3:2HK!s2$:i3;4regs!s4$;i3<3!t+'<i3=3!ss'=i3>1m!s1$>o").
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
  ltac2:(KReplay.run1z (kr_t_If6_4p ()) [] "#+epp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Ag006bS1Bp,1sO1g008>S1C!s4+9[S1Dg00:iS1Eg00<8S1Fp,1Sg00=H!sM%O4S1GQ1DQ1EQ!sC+>d!sC,Hf0O<S1Ig00@AS1JQ!uw$@[S1Kf1g00A]S1LQ1>g00B@S1MQ1<!s%$!ub&NO1S1Og00B^S1Pg00C:S1QQ1>Q1OO2dO3S1RO2g00C]S1Sf3O1O3Q!t4$Q1Kf2Q!t&$Q1M!v^$<!s+'!t'&TO1S1U!s2%VQ1PQ!t$&V!t$&WO2Q!s{'g00DbS1Xg013lS1Yg00EYS1Zf5O2S1[Q1Yf5f4O2!t[$E=S1\f5g00F7S1]!tN'!tE&^Q!u]&!y:$_O1S1`O2S1aO2S1bf4Q!x;BQ1AQ!w{'Q!wv'Q1GQ1Hf5O<Q1X!ux,6!ux'^Q1PO3S1c!uJ$!t-$!vJ%!sS7!t}%!y~$dO1!s`&e!s`'ZP!s`C!vw$f!s`+g!s`&1S!s_@<Q!x]%h!s_+i!s_$g00FTS1j!u}$g00G1Q1AO1O2O1S1k!sw>6!so+l!so$Q!sj$P0g00HH!sj-m!uDAdO1S1n!sr+o!sr3I^!sr-p!uWA2!uZ&qO1!sw+r!u\'K4!so%1S1s!taAh!se-t!se'LL!se+u!tTAhO1S1vO1S1w!sk&x!sk'Md!sk$S1yO1S1z!sn>!z|${!sf&|!y3'WB!xRC4O1S1}!u5+~!vm&GO1S20!umA}O1S2!up+22!sa&HO1S23!saA<!{6%24O1S25!si+6!un'O<S27g00OZS28g00PbS29g00QNS2:!}q$!}&+O3Q!s9&!xa$2;!uf@!t@%<!t@+=!u'%27Q28Q29!sq'!~#+!t+3>!vlA!v1$?!t++@!z[,1S!ur'2!ux'!s%2U!#9s$!s$2!tD$A!vlAfO1S2B!tD+C!tD'!{|%WBg00Qlg00S>S2DQ1y!s^$!uI&O2!s4/S2E!t9>=!t1+F!vU&!v9&1S2G!s^>T!s^+H!ti&MQ!}&%S2IO3!uN<!}M-2J!s`&^O1S2KO3O2!s$Cg00S[S2LQ1?!s%$Xg00T5S2Mg00U9S2Ng00VAS2Op,2fxf8!tJ$9!wl-<!#3&&!s%5!s>$2?!wl'S2P!s1,Q!x-/S2R!u7&Sf;g00WCS2TO5Q!tD'0g00\ZS2U!#<x$]:S2VQ1yQ2Df9f:O2S2WO2!th4!tk'!t:3X!t:&Y!sX7!z3/!s2$!u',!sl1Z!sl&[n010!s#$20000f;Q2TO5!xV&I!x\00!x#'V!sb&\O2S2]!y:$W!#41'\!uP$!uG$!s_'1!s_'O!s_&^!#4i0S2_!#Bl$Q10Q1>O1S2`Q1JQ2Ug01Y_S2a!va$ajS2bQ2`Q2^Q!s/&\g00bJS2cQ2`!sp%dO3S2eO2g01^=S2fO3S2g!tY,2f1O2S2hQ1Kf:f1O2O3!tI%i201rpB1120!yr'i211RpB0121O2f5!sk,8Q!#=j?9Q!#=O?9Q!#=4>9Q!#<q$k!s>5lO2Q!#<#39Q!#;d$p!s>5rO2Q!#:t39Q!#:\$u!s>5xO2Q!#9u39Q!#9_?9Q1~O2Q!#9<39Q22O2Q!#8q39Q26O2Q!#7g39Q2=O2Q!#6y39Q2@O2Q!#5s39Q2CO2Q!#4x39Q2FO2Q!#4X39Q2HO2Q!#4809Q2JO2Q!#3pH!su0:!xQA:!xQ@:!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQA:!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQ7:!xQMQ!#9<,Q2MQ2N!#7g'<Q2Sf?Q!#7{0Q2UQ1:Q!#7q'=f>O2S2iO2Q2YQ!#6W3?!#6W9!#6?%i!#6?1!sm$!#5m&2`Q!#4s'!#4j$>!#4j-!#4e0!#4`'0!u},<!znA=!zn@=!zn:=!zn:=!zn:=!zn:=!zn:=!zn:=!znA=!zn:=!zn:=!zn:=!zn:=!zn:=!zn:=!zn:=!zn7=!znN!ss/>!x0@>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x0A>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x07>!x0K!#3v=@Q2SfC!#3vAAfBO2S2jO!#3v8C!#3v@j!#3v1!sm$!#3v<B!#An$k!#3yL@!zP@A!zP:A!zP:A!zP:A!zP:A!zP:A!zP:A!zPAA!zP:A!zP:A!zP:A!zP:A!zP:A!zP:A!zP:A!zP7A!zPL!sq/B!wh:B!wh:B!wh:B!wh:B!wh:B!wh:B!whAB!wh:B!wh:B!wh:B!wh:B!wh:B!wh:B!wh:B!wh7B!whI!#38=DQ2SfG!#38AEfFO2S2lO!#388G!#38@l!#381!sm$!#38<F!#@0PD!z,:E!z,:E!z,:E!z,:E!z,:E!z,:E!z,AE!z,:E!z,:E!z,:E!z,:E!z,:E!z,:E!z,:E!z,7E!z,J!so/F!wN:F!wN:F!wN:F!wN:F!wN:F!wNAF!wN:F!wN:F!wN:F!wN:F!wN:F!wN:F!wN:F!wN7F!wNG!~S>HQ2SfK!~SBIfJO2S2mO!~S9K!~SAm!~S2!sm$!~S=J!~SQH!yk:I!yk:I!yk:I!yk:I!yk:I!ykAI!yk:I!yk:I!yk:I!yk:I!yk:I!yk:I!yk:I!yk7I!ykH!sm/J!w4:J!w4:J!w4:J!w4:J!w4AJ!w4:J!w4:J!w4:J!w4:J!w4:J!w4:J!w4:J!w47J!w4E!}w>LQ2SfO!}wBMfNO2S2nO!}w9O!}wAn!}w2!sm$!}w=N!}wQL!yQ:M!yQ:M!yQ:M!yQ:M!yQAM!yQ:M!yQ:M!yQ:M!yQ:M!yQ:M!yQ:M!yQ:M!yQ7M!yQF!sk/N!vr:N!vr:N!vr:N!vrAN!vr:N!vr:N!vr:N!vr:N!vr:N!vr:N!vr:N!vr7N!vrC!}C>PQ2SfS!}CBQfRO2S2oO!}C9S!}CAo!}C2!sm$!}C=R!}CQP!y7:Q!y7:Q!y7:Q!y7AQ!y7:Q!y7:Q!y7:Q!y7:Q!y7:Q!y7:Q!y7:Q!y77Q!y7D!si/R!vX:R!vX:R!vXAR!vX:R!vX:R!vX:R!vX:R!vX:R!vX:R!vX:R!vX7R!vXA!|g>TQ2SfW!|gBUfVO2S2pO!|g9W!|gAp!|g2!sm$!|g=V!|gQT!xu:U!xu:U!xuAU!xu:U!xu:U!xu:U!xu:U!xu:U!xu:U!xu:U!xu7U!xuB!sg/V!v>:V!v>AV!v>:V!v>:V!v>:V!v>:V!v>:V!v>:V!v>:V!v>7V!v>?!|3>XQ2Sf[!|3BYfZO2S2qO!|39[!|3Aq!|32!sm$!|3=Z!|3QX!x[:Y!x[AY!x[:Y!x[:Y!x[:Y!x[:Y!x[:Y!x[:Y!x[:Y!x[7Y!x[@!se/Z!u|AZ!u|:Z!u|:Z!u|:Z!u|:Z!u|:Z!u|:Z!u|:Z!u|7Z!u|=!{W>\Q2Sf_!{WB]f^O2S2rO!{W9_!{WAr!{W2!sm$!{W=^!{WQ\!xAA]!xA:]!xA:]!xA:]!xA:]!xA:]!xA:]!xA:]!xA7]!xA>!sc/^!u[:^!u[:^!u[:^!u[:^!u[:^!u[:^!u[:^!u[7^!u[;!zt>`Q2Sfc!ztBafbO2S2sO!zt9c!ztAs!zt2!sm$!zt=b!ztQ`!wx:a!wx:a!wx:a!wx:a!wx:a!wx:a!wx:a!wx7a!wx<!sa/b!uA:b!uA:b!uA:b!uA:b!uA:b!uA:b!uA7b!uA9!z9>dQ2Sfg!z9BeffO2S2tO!z99g!z9At!z92!sm$!z9=f!z9Qd!w^:e!w^:e!w^:e!w^:e!w^:e!w^:e!w^7e!w^:!s_/f!u#:f!u#:f!u#:f!u#:f!u#:f!u#7f!u#7!y]>hQ2Sfk!y]BifjO2S2uO!y]9k!y]Au!y]2!sm$!y]=j!y]Qh!wD:i!wD:i!wD:i!wD:i!wD:i!wD7i!wD8!s]/j!te:j!te:j!te:j!te:j!te7j!te5!y%>lQ2Sfo!y%BmfnO2S2v!y%:o!y%Av!y%2v!y%An!y%Ql!w&:m!w&:m!w&:m!w&:m!w&7m!w&6!s[/n!tK:n!tK:n!tK:n!tK7n!tK3!xM>pQ2Sfs!xMBqfrO2S2w!xM:s!xMAw!xM2w!xMAr!xMQp!vh:q!vh:q!vh:q!vh7q!vh4!sY/r!t1:r!t1:r!t17r!t11!wq>tQ2Sfw!wqBufvO2S2x!wq:w!wqAx!wq2x!wqAv!wqQt!vN:u!vN:u!vN7u!vN2!sW/v!so:v!so7v!so/!w=>xQ2Sf{!w=ByfzO2S2y!w=:{!w=Ay!w=2y!w=Az!w=Qx!v4:y!v47y!v40!sU/z!sU7z!sU,!va>|Q2Sp+01@!vdB}f~O2S2z!vd9!sh,!vg<z!vg2z!vgA~!vgQ|!ux7}!ux,g01dBg00Z@S2{!$wm%2D!u,$p+01AO2S2|O2g01ddS2}Q1\Q!sN,|O2Q1YQ2|!s:+O2Q2V!sH1O3!s91!t'$Ap+01BO2S2~O2Q2UQ!t%3!sL$Bp+01CO2S30!t8%30!t80!x';p+01D!x-&!$>B8f!wt<!$>3A!tf$Ep+01FO2S31!x'-!u3+31!x1@!sc$!x4F1!v06C!uQ$O2S3!$lZ$]WS33g00^8S34g00_AS35Q2N!t2$g00`HS36!s_$g00aMS37Q1;Q2bQ1;!u?$!s1,D!s1%!t?-!s@$,2WBQ2cQ1;O1O3O3S38O3O3g00bjS39!s0$d2S3:g00e6S3;O4S3<O3S3=g00f;S3>Q2fg01eHS3?g00hVS3@g00i_S3AQ!s%~!s%&g00j>S3BO1O1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dg01oTQ1MQ18O1S3eg02AX!s6$7O1S3fg020]Q3@Q!s[%g!s1$!sk$hO2O2S3iO2S3jO4S3kQ2cQ34O1g01c1S3l!xR$!yb$!{1%O2S3mQ1;!z'/g024[S3nf0Q1]Q1^Q3eO2S3oO2S3pO2i221z!ze$2Q!sw%!sh4f0!{/&2g014HS3qQ!%,J+vO1S3rO1S3sO2S3tQ1\Q1ZQ1^O2S3uQ1YQ1ZQ3sO2!s?'!tR%!sS$vO2!|C%S3w!s/'x!sY&!sg%yg010>S3zg0150S3{!sc%f1O3pB0000i232Ha!tl$3S3|Q3yQ3z!tD'!t-+!}K$3S3}Q!u2%3fO2S3~Q!to,f!to3fO2S40!to+4!%5i%S42!t2&!tZ&f!tZ,!tT&43!tT0!sk,!tT&44!tT&1`O2S45!tT,1`!tT,a!tI,6!s/'7!tI01`!tI58!tI0!sk,!tI'9!uw'eO2S4:!uw-e!tI+3o!tI,;!s/'<!ul1e!tI5=!wB1o!tI3>!ul'wO2S4?!ul-w!wB2!sH%@!tT,A!s/'B!uw1w!tT5C!wB1@!tT3D!tT'!%%T&2S4E!tZ-!s=+!t`1!sT-F!tf,G!s/'H!tf1!sT&!tl5I!tl1F!tl3J!tl'B!t>,K!tl-B!tl9!sT-L!tl,M!s/'N!tl1B!tl;O!tl1L!tl3P!tl%g015TS4Q!tC,R!tq,!s=,!tq0!sT/S!tq,T!s/'U!tq0!sT'!tq5V!tq1S!tq3Wf1g016mS4Xg017Gg017mQ!#3U%O2Q3ueS4YO1S4ZQ4Tf4Q!s3%[Q4Mf7!s3&\Q4Gf:!s3&]Q4Af=!s3&^Q4;f@!s3&_Q46fC!s3&`Q41fF!s3&aQ3wQ1;!s%&2cg018NS4bO1g019:S4cQ!s3&j>S4dQ1;g019ZS4eQ1;f2O2S4ff1Q!s5%3O2S4gO4S4hg01:8S4iQ1;!sd$:VS4jg01;:S4k!s;';eS4lg01<DS4mQ4mg01<dS4ng01=hS4oQ!sQ&Q4lQ!sG$Q!sB$>LS4p!tX%@AS4q!u3$!tJ$rg01?ZS4sg02=`S4tQ1;Q!sG&!%?&%2S4u!s9'<!s9+vO3O4g01@dS4wO7S4xg01AhS4yQ4mO1Q4xO8g01C1!ta,nO2S4zg01CSf0f2Q4XQ2Ug00gDS4{O2S4|Q!%%p&DEf0f2O2Q4{O3dg01E1!tN$Zf1O3O4S4}i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!z%$7i284__x!#;>$8i294__x3!s4$9!xJ,1\f0Q2Df1!w|%~!{\$f1Q2Df2f3!#D/$!z]+7!s+$8!s+$9f0p+01^p+01]!#<W+IO4i2:7__arith!tf$:i2;7__sat80!s7$;i2<!s7%78!s7$<i2=!s7&6!s7$=i2>!s7&4!s7$>i2?!s7&2!s7$?i2@!s7&!s{%@i2A!s7%6!s{%Ai2B!s7&!s{%Bi2C!s7&5!s7$C!s='D!s=&7!s7$D!se'E!s=&9!s7$E!t5'F!tF&1!s7$F!t]'G!s=&3!s7$G!u,'H!s=&!tA%H!s+$=i2I!s=&!tA%I!s+$<i2J!s=&!tA%J!s+$;Q3nQ3mQ3oO2S50g02CR!s6%Q3tQ3xQ3|Q3}Q3~Q42Q43Q44Q45Q47Q48Q49Q4:Q4<Q4=Q4>Q4?Q4BQ4CQ4DQ4EQ4HQ4IQ4JQ4KQ4NQ4OQ4PQ4RQ4UQ4VQ4WQ4ZQ4TQ4[Q4MQ4\Q4GQ4]Q4AQ4^Q4;Q4_Q46Q4`Q41Q!#391!#3?%bQ4bg01gTS51g01h@S52!}Y%hiS53Q1;Q3GO2S54Q!s?$Q!s:&FO2S55!s4'BO2S56!#I^$1iRS57O2Q2!#41$O3S58Q!#4>%Q4d!~9$!s+3g01j\S59!}Z$f5!#4F%5O2S5:O4f5Q!sA&O4f2!s2-!sv'!s_-!t$/g!s_/S5;!sF,!t,$4O2S5<!sJ1=O4O4O4S5>Q!#5[%Q4j!#4~6Q!#5=8Q4p!t/$rQ4sg01EPS5?!uV%?7S5@!w=$^O2S5AQ11Q1_!v>%BO4Q4wO7S5CQ!#4i'j!#6E9=DS5D!taU!tK&ZO2S5Eg01BJS5FQ4u!tI&!uFBuQ5FQ4r!sS&O7S5G!txB!t\BE!sw$qQ1;Q2BO2!uw+H!s}m<!s}-I!s}m?!s}-J!s}+!wYX!s}%t!yH'uO3S5K!wWH5KQ4sQ!yr$Q5AQ19O3!wb+O8!s$'Q4zQ4}pB212!#7L$!#5:$6!#9v$!#9n$!#9f$i2K4__x4!s4$Ki2L4__x5!s4$LQ!#3;11\f0Q1aO2S5LQ1X!#A_$f2O2Q1Y!%=v$O2S5M!s>&6O2S5NQ!s%%!sT'Q2Df5!sA%O!#CM$5OQ3o!#:l/!s+;!#;+1!s+$K!s+$Lf0!%Ur,!%V+&!#Cp&!#;S+p+01Wp+01Xp,:Hdistbits0p,9Hlen!s2&6H!s/$O:S5P!vT$:!#8:$!#8W$!#8t$!#99$!s+$?!s+$@!s+$A!s+$B!s+$C!s2-D!sD-E!sV-F!sh-G!sz-!#:&%!s+$!#9w%!s+$!#9l%O3S5QO6g02D5S5RQ3fQ3mO2S5Sg02E>S5TQ3m!#9x~!#9xf!#8j,!#6rD!#5uCQ!#4ED!#3hD!#33D!~Vc@Q1;Q2:Q!%Le8!s%Y8!%K,6O1S5!%RP8!sE+VO1S5WO2Q5FQ!#4'P!#9G$MQ!si%X!#5m'!#40X!#4$$!#3x$S5Y!y>4LQ5MQ!#3O15WQ!#3F,!tQ$!#3F_S5ZQ!~L~!~La2S5[O6Q1\g00kfS5\Q3<Q3dO2S5]Q!s4&jO2S5^O2eQ!#fT+!s?$kO4eg00lkQ34Q3=O2S5_O6g00mLS5`!sQ/2b!sI$!#a>'O3S5aO4S5beQ5bg00nTS5c!sJ$!t1'GQ!#gZ$DQ!#gU1F!#g`-!#g/$Q39O3Q3:Q3;O4S5dO3S5eQ5af0O4Q!tX+GQ5dQ!tE%feQ5fg00ocS5!#j5&!#j2$EQ2^O2S5hQ1!#l$$!$Dq2!sK&\O2S5i!sK&F!uH%j!sN51xO2S5kQ1S!#mJ+!sR$l!sR6|O2S5m!$F:-S5nQ3zO2S5oO2S5pO2p+01CQ5gQ5jQ5pp+01B!s4$lQ5of[!s1$nQ3zfWQ1P!#EM$O4!t9,!uM$!xF$6!v^&!vz1G!w,/!vz8qQ3hO2!v31!u~$Q5\Q5qQ3g!sD4k!sD-d!sD4m!sD-@Q3AQ3cO1S5rO1S5s!sT&3z!#nV&S5teQ5teg010ZQ5q!wT&bg011cS5u!#G=$2CS5vO2S5wg013LS5x!~L$vQ1OQ3hO4Q2bQ5wQ!s=,VQ3g!s=6wQ3d!s=6{Q5sO4Q2cQ5w!#nO$O3O3S5yO3S5zeS5{Q5zQ5g!#@$'p+01HO2S5|Q1\!s3$!#@y%}O2S5~!sN$!sQ-GO2S60!sQ&G!sQ%61O2S62!sQ/!#t4,S63!#q^/4@O2S64O2S65!t+0!yo$2S66Q1\!#pe$3vO2S67O2S68!z&%69O2S6:O2S6;!yg$|Q5}!#>1~!#>1Vp-0!zx$!#Oi&!s-'eQ1;f1O2!#>4C!#H%\!#Kw&S6<g01ADS6=!s[7f3O6O7!#=j'6<!#:WBi2M4__p!#Zg$M!uW&!x$'f0O2!uN$!s4%1!#Z@5Mf0Q1Yp+01ap+01`O2S6>!s5+[O!#WI$!#9z~!#9zWS6?!#D~~!#D~f!#W{&Q51!#WX&!#Wa'5!#Wj0CO2S6@Q!#W_$O3Q!#W\16A!#W\=!#Vp&6!sB1!{9$6O2f6!#WL,!s2-!s4$!sX0f!sQ2!t,&<!s\1!#X:,!tN:g!t5:!sO35:!t$3O4S6B!#X<`!#em'd!#58$CQ4sQ!#fD121!sB%DQ4r!#Qc'!#TD_6DQ4sQ!#Y3+6E!#IPd!#U]L5!#U]+6F!s}f6C!su+!#YQm1!tt-!#Lg+5CO8S6I!#Hubi2N4__x!sL%NQ!}@51\f2!#UA$0O2!#i/$6!#;j%J!#IB+5NQ6J!#I,C!#I3C!s+$N!#ik$`!#U^5!#<`+!#Ug,afLp+01Z!#U_=7Hwnext!#Ui,!#5j$!#J@~!#J@X4Q5gQ62Q6:!s/$0Q61!#>J~!#>J]!s%2!#6i,!#49a!#4%/rQ6D!#3qK!#?L\6D!|q+KQ!#?G98!#?G/!#4M[!#3pD!#3CD!~f-6<O8S6L!~fc!~^%!#AB0!~g90f5!~g%XQ5Nf7O2!~d05N!~dk!#BC'!#B4%!~mK`!~m%[!~mP!}G%!~m~!~mYp+01A!~r&5Q69!s/$3Q64!u:/!s0&1!sN&8Q3z!s/$6Q67p,3HW0!#tq~!#tqk!#Ct+6@!#Ck0AQ3BO1O2!#Cm%!#Ck1!#Ch7!#sT2!s64:!#s:/6M!#B~5!#Bt'!#t]-5Q5=!#t|0O4!#5DB!~Pg!#>mK1_!#>m'!sz_g01k:Q!#o;%!t#%}O2S6NO3!#nt01Q3r!#H:$O!#D?f!#75%N!sr4!#F;?rQ4sQ!tO+!#5bbQ!#5P2YQ1Zf4O2S6PQ!s%%1\Q1jf3f4O2Q3vO2Q1[Q1\f5!$>K0!#5RU!#oe?g01k]!wc%m0!#W3&p,2WB!#okD!~h$1p,4HWN0O!#5@$!#A5~!#A5Z!#_-$S6Q!#_1'!#TA%g01F3S6R!#_3%F!#_32H!#_>-!#_366SQ3aO2S6T!#h=$6TQ1a!#:i&!#[+'6RQ6SQ3bO2S6U!sO&U!sO>cO2S6V!sO&VQ4@!sO:5rO2S6W!sO&W!y?$O2!#_R-6XeQ6Xeg01G8Q6SQ2bQ5ug01HBS6YQ1;O2S6ZQ5xQ!s4$Q3aQ1a!#^m$!s=0b!s=9cQ4@!s=55rQ3v!#_C$6ZO1S6[!#_F'6\O2S6]eQ6]Q1PQ3zeQ3zeg01Ha!wI&G!wI3I!wT/!wI6Q6[O2S6^eS6_Q6^Q1Pg01Ik!#gW%K!s}&H!s}3J!t0/!s}72c!vH%K5S6`Q2UO2O1S6aO4S6beS6cQ6bg01L<S6dp,2fxQ2Ng01MIS6eQ3KQ2bQ2UQ2fQ2cQ2U!#4{$fg01NUS6gQ5yQ6\Q6a!uW2K!tn/!tc%S6hQ39!td%Q2R!&>Y%2R!&Si&9Q2R!&Si$6ip+01LQ2Tg01O^S6jg00j]S6kQ2XO1S6l!xl$vQ3@Q3B!$S_$!s4&!#;S%1S6m!s<-CO1S6n!s7-DO1S6o!s7-EO1S6p!s7-FO1S6q!s7-GO1S6r!s7&5s!s/33@Q3J!tY0K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40Y!s40Z!s4,i!s=-\!sK0]!s40^!s40_!s4,d!zU$v!#i$+!s$KS6s!s95t!$Cg$PhS6uO1Q3AQ5rO1S6vQ!~G3aQ1MQ5UO1S6w!~}8!s=8cQ5X!~}8!&FX2!s%v5V!#z}>!s$GS6xO1!uL6B!u5&!sE$1S6y!sJ6!|_%Q!sB8C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=%!#=G+!s$cS6zQ2cQ6`O1!#<?$Q6`Q6`!#<:${!sA2!s%&vQ1;O2Q6YO2Q5v!sQ%|O9S6}Q5aQ4X!#=,$QoS6~Q4!$#r%2S70!u>$!s9+Q!sU$O4S71O2Q1JQ70g01S9S72Q2NQ!#=;$4{Q6fQ6gg01T;Q2R!#=-$g01UHQ1;Q6hO2Q6aO5S73!$%,'8Q71O3dQ4|g01UhS74Q10f0O1Q10f1O1Q1!#{^$0f2O1f1f0!$oW%;g01VFS75f3f2O2Q!s/$1O2O3S7!$^d%!sN%Q75!$;4$!s/%0O2!sh&0f3O1!sA$!$kv%S77Q76!sB&4O1!t$$!sB&g01W0f2!tO%f0n20!$mx&12!s-%0i2O2b!$P4$Oi2P2b!#te$Pi2Q1n!s1$QS78Q!uW47!#K/$O!s+$P!s+$QS79f0Q19Q2SQ1SQ2RO1S7:Q4XQ1;Q2R!wI%!uR$!sK%!uT$Q19Q7:O2O3dO4i2R1!#I@$RS7;f4f3!u4&L!$pn-g01WTS7<!#C]%J!#C]2L!s1,K!#I#77=g01XZS7>Q6}O1S7?!wh%XQ!&WA&Q!&W<$1ZgS7@g01\0Q5yg01]9O2S7AQ7?O2O2Q2fO3S7BQ!$p_1L!xB'C!#NX,0!u0%^]S7D!#Eo%MQ7=Q6}O4!$s84JQ!#CQ$MQ2TO5S7E!$s;,!$&G$!u;$_bS7F!u;&GO2O1g01`eS7HQ7=!se$g01amS7I!sJ&JO3!$sY%O!$r>/!$tm/!vx+K!vx3M!w'/!vx8KQ!vk0!v:5M!v:'L!v:2Q!v5+NQ7K!v5:K!$vG%N!v5&M!v55KQ!v$%Q7HQ7K!sv&!un9!$w[@L!t:&!%wj$S7N!$w^-Y!s@,!$wE@M!tP$O2S7OO!$wE57O!$wEC!%xD;S7PO!$|V/!x+1M!x+3O!s1,N!x+9Q!x+CO!x+'R!x+<PQ7Q!x+:M!vp&P!vp&S!x+5Q!x+/Q!sv&!x+3!u]0N!u]3P!uh/!u]8TQ7?f1!u]51K!#75$!uc&P!uc'U!uc<QQ7T!uc:N!uc&Q!uc&V!uc+1!uc'T!uc/T!sv&!uc1!zaAP!t2&!%u0$S7W!za4S!zaF!w,$RO2S7X!za8X!zaD!%ub;S7Y!za0!w|+P!w|3R!s1,Q!w|9ZQ7?f3!w|86!w|-S!w|'[!w|<T!tS&Q!tS3S!t^/!tS8\!x\:Q!wP&T!wP&]!wP+4!x\'\!x\/\!sS%!x\3!uQ57!uQ-T!uQ'^!uQ<U!uQ&R!uQ3T!u\/!uQ8_!uQ:R!uQ&U!uQ&`!uQ+5!uQ'_!uQ/_!sS%!uQ0!{,AT!t0&!%sN$S7a!{,4W!{,FUp+01VO2S7b!{,8b!{,DVf1O2S7c!{09d!{00!wm29!#C3$cO3S7e!wd<X!wd&U!wd3W!s1,V!wd9f!wd:U!vZ&X!vZ&g!vZ+8!wd'f!wd/f!sS%!wd1!tr/Y!tr&V!tr3X!t}/!tr8h!tr:V!tr&Y!tr&i!tr+9!tr'h!tr/h!sS%!tr-!yVAX!t-&!%pq$S7j!yV4[!yVF!sO$ZO2S7k!yV8k!yVD!%qK;S7l!#5]0!w3'[!w3&X!w33Z!s1,Y!w39m!w3:Y!v'&\!v'&n!v'+<Q!$Ik-Y!tA3[!tL/!tA8o!wk/o!t3%!wk0!tZ3Z!tZ&]!tZ&p!tZ+=!w>$XO1S7q!sH,O3S7rf0i2S1x!vM$S!sz&!s`3!u<+Z!u<3\!uG/!u<8sQ6l!u<+s!tK&cQ6uO1O3S7t!uD<[!uD&^!uD&u!tb+>Q!u<%!s@%!xp'ef0O1Q7rQ78Q!#M1'YQ7q!#M%&X!#M%2Y!#M%+q!#M%%!#L|$!#3o&!#fw$X!#fw,XO2dO3Q7qO3Q3lQ1:Q7q!zS$!u43]!u4&`!u4&v!u4+@!$5-&!u3%i2T1b!wD$TS7wf1Q2Yf0O6!sx5\!sx&!%rG$S7x!sx+?!},&!%ra&g01cOS7y!}z>^!ss&a!ss&z!}z4a!}zF_p!$Fp%7{O1S7|!}}6{O2S7}!~$B`!#8X$~!~'88!%8^&1f@Q5g!za'!vo-!u$&`!u$/!'?&\@O<S8!#VR':Q1Kf@Q2\O2!un,^!us$O2S82!#4j682O!''8,AQ!''&2!v%7k!v%&_!#5'8S83O2S84f0Q5gQ81Q83g021fS85!u_[!zd$f@Q2eQ4|p+01Wf8OAg0238S86!up+1WQ2`eS87O2S88!~l0]!~l3_!s1,^!~l889g023VS8:Q6tQ87!xQ$!#Ho$RQ3f!vX$O1S8;f<Q87O1S8<!}t$:Q8;O2S8=O!#Yr$:Q88Q8;O3S8>Q!t{+AQ1R!t{%?O2S8@!t{0^!t{3`!u-/!#t=6!ts&?!ts+!x/&f=Q8?O1!tg&!xF,2!tk,@!%{Q/!$^',fB!$][$8A!yd,`p+01aO2S8BO1S8C!yg6BO2S8D!sl,C!yj:S8E!ym01KfD!#FP,a!ys5S8FO!%Bi$:!wM-!t>$GO1!s<$JQ1:!#PA$!t~%ap+01bO2S8H!tH%012Tg025;S8IQ1;!sq&1SQ8GQ8B!#6}%1:!{]&1SO2S8J!%D,%8B!sC$JQ1;f0Q8H!sv&2!$4Z~!$4Z]!$XH3!$Oa&1!$2h+!$2f+!$k@@g02=9!$ko-!$-cDS8K!tW&!#:g$2Df0f1O2S8LQ8L!xH$!$,k'S8Mf0p+02:p+029O!%1B$!$+Z~!$+ZWQ8GQ5TQ8B!x`~!x`Y5YQ5Z!$y~B!v|&p+023p+024!$y~F!up$!$nU~!$nUYO6O8Q8Af1O6Q5gQ8EQ8FQ8Df1i2U2_H!zB$U!#3g$f<f1g02?CS8Nf1Q2e!#9>$f0O5O2i2V2Hr!sU$Vi2W2r!%B0$WO4O4i2X2A!%6H$Xi2Y3A2!%8@$Y!$Wg$i2Z3Hms!s9$Z!s+$Ri2[4__rc!s4$[!sp$Zi2\4Hinv!s4$\f1f0O2n211100001012!s/$0!tF%Ri2]3Hf!t_%]!sSE^2H!'?R$^!sRC!#?~%!sL&0!sL-12S000i2_1e!u-$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!uy%ci2d4Hsc!%;~$di2e3Hs!v$%ei2f2Hc!tQ$f!#mC$YQ32!$hn,Q33!$s&$Q3>Q4{Q3?Q3dQ3jO4S8O!#pl&!%T50YQ3p!sh-!#72&!sI0f0!sH6!$E0~!$E0^!#7W3h!$QK_5KQ5FQ4v!$P5&8P!$@%'8P!$?ONQ!$?=-8L!%0B%Q4~f3!%CM>!w@+!#E]']fI!#K}%!#8%~!#8%X50Q5QO6Q5SQ!${7$YQ5^Q5]!$zt48OO4eQ5_O6Q!$zb6!zm,O3S8QO4S8ReQ8RQ!$z]$5eQ8Q!$ym5!sP%SeQ8SQ!$r}'5~Q!$pp-!$i~~!$i~X!$S~5!$i~2!$iu1E!$M':S8T!$ipE!$L|&6M!$L?0!%A{2f!%B\/5Q5;!$ME/!$N'<!%B&'8U!$M;CE!$Z|Y!$ZL97O6!$JSC!$[?-!$Zyq!$ep+!$Z-]!$Z$7\f4Q1aO2Q1Xf6Q1Yf1!$Z/&[!s%'b!#3N'!s+;!$YtB!$u3$!${g%a!%%>$`!%<GAap+0!sW%[!#ABE!#4]$!$eW~!$eW~!$eW~!$eWC!y%3!~J-!|vE!|T;K!$q_C!%It0!|<qL!$T^oXQ6PQ1Yf4!$nr%!$Te'6P!{zY!#`H$a!{gB`!{bK!%V7$!$bL~!$bL_!$T&%!$QF%Q!$Oj%!$Nq$6cQ6bQ!$M^+Q!$MY-4{!$MY,8VQ!$MT3!$M71!$Lu+Q6jQ6kQ2ZO1S8WQ!$Gw+!$Lk+!$L^'!$LV'!$LN'!$LF'!$L>'!$L6'3hQ!$Gu58X!#hY&Q6vQ!$;?,!$;/,6|O9S8YQ8QQ4XQ!$:R3!s@$O4S8Z!#a&$70Q!$:M1!uw%!$:,/8Z!$:,$Q!$64<Q7<Q7=Q7>Q8YO1S8[!$5J7Q7@Q7AQ8[O!$56'8\Q!$4w3Q!$4r08Y!#o0'!$4X7Q7F!tD&]!#l$'!$4N$Q7I!s@&^!$4II7KQ!u208\Q!$3RB!tm/!$387!te-!$38%!t]:!#tv5!$2v0[p!$2v-!$1W:7Q!u:5!$0`A!u:/!$0F7!u:-!$0F%!u:4!tL'TQ8[!$/f,8\Q!$/IB!tL/!$//7!tL-!$//%!tL2!vX7W!vX4!$-m'!$,N47ZQ8[!$+n,8\Q!$+Q?7\!u+0!$'W7!u+-!$'W%!u+3!t:,!$':>7_!t:0!$&@7!t:-!$&@%!t:0!v>7a!v>4!$%~'!$$\48\Q!$$H?7f!tr0!$#N7!tr-!$#N%!tr1!$#N07h!sx0!#~T7!sx-!#~T%!sx-!uj7j!uj4!#~:'!#|s<7m!tX0!#{y47o!tX/!#{A%!tX0!s`%!#{#2ZO1S8!wu$!#{#'8`f!#ZJ$!#zz=7sQ8W!t=%!#z,1!#yk/!t$%!#yk68`!#yk/[Q8_!#yk&Z!#yk2[!#yk'8_!#yk=Z!#yk,Z!#yk$8_!#yk'8_Q!#xz$[!#xz,!#x`0!wS$!&lC'!#x[4!#xA0!sT$!#xA'!#vqF!sX$!#vq'!#tH/Q!#tCed!#tC-!#rA%!#t,'89Q8:Q8X!#sH+8;Q8<Q8=O6Q8>!#q#/A!#q#%aQ!#z>&7}!#qE/!#pW9b!#pW2C!$3:$!#zC1S8c!#pN47{O2S8d!#pN08C!#p:&Q!#p52dQ7{Q!#oy'7{!sD$!#oy&B!#oy~!#oy_8KQ!#mz&9p+028!#mz~!#mz`dQ5TQ7{!#mz~!#mz}!v|%p+022!#n#$!#mz~!#mz~!#mz'af0!#mz%bQ8cQ7}!#_k~!#_kc!#xD9!#_153!%+c2!#xf,f3!#_C/3!s@0!sm@!#_e&3!ss9!t#1!%,_D!%I8FnO2S8e!%<0+6D!%IR,_O!$FX$8f!%'rf8fQ5FQ8e!sr3!#``95O6!#UzU!#_&1!&/p%!%tQ%Q1YQ2D!$`t$f1O2f5!#UjEMf!&RJ,[!#9>4!}n':!#kz'fIfeO!#uD$!}O~!}OYi2g2H!$=\$g!#x0%;f1Q!#x'$d!#x'-!sJ$V!s+$WO4!#@L%!#wd%!s2$!#w]%!s+$!#wU%!s+$\!#vLG]!sLH!#w@c!tl$_!s+$`!s+$a!s+$!#w'$!#v_$d!s+$e!sp$ff0O1n200212T!sq%2!sz$!s'$i2h2b!sy%!&5]$T!$G$@@!$<+%!'yM@~O!&V$;!'yGA~O!&Zv0~!$G2CB!$G2:!#I:+ei2i3K!|c&ii2j2K!|{%j!w++0!wR9i2k2K!&#$$k!wX7!sR1l3K2!&#c$l!#}ADm3K1!~?%m!sSEn3K2!#B&$n!tUEo3K2!ur%o!sSEp3K1!v7%p!sSEq2K!u%%q!sREr2K!s~%r!sREs3K3!$l~$s!sSEt3K3!s3%t!sSEu3K!#6E%u!sSEv3K2!s3%v!sSEw3K1!y\%w!sSEx3K1!y]%x!sSEy3K1!x-%y!sSEz3K1!s3%z!sSE{2K!t#%{!sR=i2|3HK'!~k$|i2}4Hle!$qW$}i2~2Ho!s2$~i303H!#:R$30i312H7!s2$1i322HK!s2$2i334regs!s4$3i343!sr&34i354opw'!s4$5i361m!s1$6o").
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
