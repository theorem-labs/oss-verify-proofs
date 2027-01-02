(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_7 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import IfSpec6p If6_1p If6_2p If6_3p If6_4p If6_5Ip If6_6p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_If6_7p () := KReplay.lz_vm "#$@jC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!s{U4D17b3J6P6If6_1p7KREGS6pC9!sqT3J6S:InffastCtx6ffx_ofC!u_e<!u_&State:is_lenbits!t%s;is_dist!t&$!uvY8ISLayout<codeptr_addrC;!w^Y2DP2Zi4IS6P:is6_LENFIX!stf;is6_DISTFIX!wgzcode!wg{!t&$!z_eMEMINV!|C[2DP5DPImg5pseg!zKg6ZIface7arr_lenI!#5K<Z!~JX!vz@9ic_outbuf!#3LfSAVED6pC!#5<p4f_ob!#6Z15Logic2eq00C8!t<UPropExec4getrK!#8$C!#9==1Z!#96-!tj-4True01C!t'@4BvWf!{:V2E1:SymEx2Expr2zw!w9v!x5s6f!}|$!s|r5f_lenC56Stdlib6ZArith6BinInt1Z3add!t@uout!w7uin!w7uhold!s|ubits!w8<2le!sB>t!wp=pow!sC=sub!x5sx_beg!#3]73and00!~R@1!#7/r8ic_input!#Ds;4bool00!#;HY;!#;H%Safe9window_ok!#9Ets_!t'%K!u=A1!#<#qgetC!t@;9andb_prop!yv=leb!sC=eq!z;s7x_wnex!u&=4and!tCwsiz!}U=3ltbC<!tBT!#>E07p3FXG4Walk6SIMRESK!#6~rstep!yXh!s}/9copy_tail!t#r;!t#$while3!v|pwplac!x<=6leb_l!#H\V!tA14p7blk_DWP!t9<>pow_pos_nonn!#6S9!#AF$0!sj<:pow!sf&!#4Dr7is_bitsK!#Dr:1!#6s;:comparison!u2>7!sL%e!#5K<list02I4!sg&9micromega:ZM!s1';!s|%!ug$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!#HGA3!vBN1!wbB!xq=!sF%!wV76VarMap1t!tX8!sD,1!sD@!y+7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L1!y6>5PExpr!{bF3Op203K!uOA!y5=!#`J&2!uQF5!t~E!v@G3!uJI!v<F3!sIE4!t;I!uQF7!yr<8B!uQ&!sH6!}g-CZ!sT$Checker_sound!sXA=!sX0!sR6!|W&4f!{B5!#8M&x00I!#VAT6CatSim6msteps!#W+amk!#RvW!#=>$D6P6Segs6p7s6p_rom!#>1e6dwp_pc!#;8;8eqb_spec!#Lvts!#GA$!#48;7reflect!#^Kt!tJ$size!#E1rfset_from!#G1q7fromptr!#G3s7copy!#[It8!v#$len!#Odl6wrap32!vw{2!vws!ux$!vwX!#Hd7W1h!sqd1p=!#r]$P_fram!#JPd1p<kregs6p_kept!#cfX9!#cf$Tac6reg_in!#VPA2C!#8,68eq_ind_r!#4x<lt!#4x$!#3w;8BoolSpec!#Ys[<!#Ys%Model3cp!#c6<6to_na!#^d<6of_natI!{Uz!#LQ34Znat5Z2Nat2i!#<{6;ZifyClasses;rew_iff_rev!#<[2Peano2l!#Oh>3max!t0B5mkrelI!#KD?!u::Nat2Z6inj_le!t4Eapp!sK68ZifyInst@!wM%_!wt%_eq!yu=max!yu7!#?d%or!#IXG6!{C9!w2%fl!uFB6!uF$2!sLB3inj!uj?7Inj_Z_Z!tY86!|v%!|-g7cpn_out!#Xzn7blk_J5c!#6ujJ98!sqmc!u`o9w3_simresC!#FS[<!#FS$_trans!#|`d5faddr!#<7q6f_from!$%LZ!vY2!z2$len!suj6cpn_i!stk8cpn!#r$$!svn!$/pY!sv+7If6_5Ip7srcn!#m`h!#CX%9!#CX$_i!ufpdist!#4Lf!#fL$op_cpn!#5`73not!#Cdk2h!~zo8slot0_in!#9hE7!#:N75False!$9%e!uW+mC3!$%W$7tactics<f_equal_hel!#GMl2e!vgo:w3c!#6d&!tpk3h".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma land_wrap32_zmask : forall h e, 0 <= h -> 0 <= e < 32 -> Z.land (wrap32 h) (zmask e) = h mod 2 ^ e.
Proof.
  intros h e Hh He. rewrite zmask_pow2, land_ones_mod, wrap32_eqmod by lia.
  apply Z.mod_mod_divide. exists (2 ^ (32 - e)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma land_zmask : forall h e, 0 <= e < 32 -> Z.land h (zmask e) = h mod 2 ^ e.
Proof. intros h e He. rewrite zmask_pow2, land_ones_mod by lia. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma dpull_eq : forall x f e,
  0 <= f_hold f < 2 ^ f_bits f -> 0 <= f_bits f -> 0 <= e < 16 ->
  (f_bits f < e -> 0 <= arr_get (x_input x) (f_in f) < 256) ->
  (f_bits f + 8 < e -> 0 <= arr_get (x_input x) (f_in f + 1) < 256) ->
  (if f_bits f <? e then if f_bits (fpull x f) <? e then fpull x (fpull x f) else fpull x f else f)
  = (let '(i, h, b) := dpull (x_input x) (f_in f) (f_hold f) (f_bits f) e in
    mkF i (f_out f) h b (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f))
  /\ (let '(i, h, b) := dpull (x_input x) (f_in f) (f_hold f) (f_bits f) e in 0 <= h < 2 ^ b).
Proof.
  intros x f e Hh Hb He Hv0 Hv1. unfold dpull.
  destruct (Z.ltb_spec (f_bits f) e) as [Hl|Hl].
  - destruct (fpull_eq x f ltac:(lia) ltac:(lia) ltac:(lia) (Hv0 Hl)) as [E B]. rewrite E. cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob].
    pose proof (Z.pow_pos_nonneg 2 (f_bits f) ltac:(lia) ltac:(lia)) as Hp. pose proof (Hv0 Hl) as Hb0.
    destruct (Z.ltb_spec (f_bits f + 8) e) as [Hl2|Hl2].
    + set (f1 := mkF _ _ _ _ _ _ _ _ _).
      destruct (fpull_eq x f1 ltac:(subst f1; cbn; nia) ltac:(subst f1; cbn; lia) ltac:(subst f1; cbn; exact B) ltac:(subst f1; cbn; apply Hv1; lia)) as [E1 B1].
      rewrite E1. subst f1. cbn. cbn in B1. split; [f_equal; lia|]. replace (f_bits f + 16) with (f_bits f + 8 + 8) by lia. split; [nia | exact B1].
    + split; [reflexivity|]. split; [nia | exact B].
  - split; [destruct f; reflexivity | exact Hh].
Qed.

(* [comment removed for export] *)
Lemma fpull2_if_eq : forall x f,
  0 <= f_hold f < 2 ^ f_bits f -> 0 <= f_bits f ->
  (f_bits f < 15 -> 0 <= arr_get (x_input x) (f_in f) < 256 /\ 0 <= arr_get (x_input x) (f_in f + 1) < 256) ->
  fpull2_if x f
  = (let '(i, h, b) := refill2 (x_input x) (f_in f) (f_hold f) (f_bits f) in
    mkF i (f_out f) h b (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f))
  /\ (let '(i, h, b) := refill2 (x_input x) (f_in f) (f_hold f) (f_bits f) in 0 <= h < 2 ^ b /\ b < f_bits f + 17).
Proof.
  intros x f Hh Hb Hv. unfold fpull2_if, refill2.
  destruct (Z.ltb_spec (f_bits f) 15) as [Hl|Hl].
  - destruct (Hv Hl) as [Hb0 Hb1].
    destruct (fpull_eq x f ltac:(lia) ltac:(lia) ltac:(lia) Hb0) as [E B]. rewrite E.
    pose proof (Z.pow_pos_nonneg 2 (f_bits f) ltac:(lia) ltac:(lia)) as Hp.
    set (f1 := mkF _ _ _ _ _ _ _ _ _).
    destruct (fpull_eq x f1 ltac:(subst f1; cbn; nia) ltac:(subst f1; cbn; lia) ltac:(subst f1; cbn; exact B) ltac:(subst f1; cbn; exact Hb1)) as [E1 B1].
    rewrite E1. subst f1. cbn. cbn in B1. split; [f_equal; lia|]. split; [|lia].
    replace (f_hold f + (arr_get (x_input x) (f_in f + 1) * 2 ^ (f_bits f + 8) + arr_get (x_input x) (f_in f) * 2 ^ f_bits f))
      with (f_hold f + arr_get (x_input x) (f_in f) * 2 ^ f_bits f + arr_get (x_input x) (f_in f + 1) * 2 ^ (f_bits f + 8)) by lia.
    replace (f_bits f + 16) with (f_bits f + 8 + 8) by lia. split; [nia | exact B1].
  - split; [destruct f; reflexivity | lia].
Qed.

(* [comment removed for export] *)
Lemma fdrop_eq : forall f op, fdrop f op = mkF (f_in f) (f_out f) (Z.shiftr (f_hold f) op) (wrap32 (f_bits f - op)) (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f).
Proof. intros [a1 a2 a3 a4 a5 a6 a7 a8 a9] op; reflexivity. Qed.

(* [comment removed for export] *)
Lemma cpn_in : forall x n f, f_in (cpn x n f) = f_in f. Proof. intros. apply cpn_keep. Qed.
Lemma cpn_hold : forall x n f, f_hold (cpn x n f) = f_hold f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_bits : forall x n f, f_bits (cpn x n f) = f_bits f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_len : forall x n f, f_len (cpn x n f) = f_len f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_dist : forall x n f, f_dist (cpn x n f) = f_dist f. Proof. intros. apply (cpn_keep x n f). Qed.
(* [comment removed for export] *)
Lemma cpn_ob : forall x n f, f_ob (cpn x n f) = cblit (x_window x) (f_from f) (f_ob f) (f_out f) n. Proof. intros. apply cpn_cblit. Qed.
Lemma cpn_from : forall x n f, f_from (cpn x n f) = fr_add (f_from f) n. Proof. intros. apply (cpn_cblit x n f). Qed.
Lemma fset_len_id : forall f, fset_len f (f_len f) = f. Proof. intros [a1 a2 a3 a4 a5 a6 a7 a8 a9]; reflexivity. Qed.

Lemma dpull_cases : forall inp fin hold bits e fin' hold' bits',
  dpull inp fin hold bits e = (fin', hold', bits') ->
  (e <= bits /\ bits' = bits /\ fin' = fin /\ hold' = hold)
  \/ (bits < e <= bits + 8 /\ bits' = bits + 8 /\ fin' = fin + 1)
  \/ (bits + 8 < e /\ bits' = bits + 16 /\ fin' = fin + 2).
Proof.
  intros inp fin hold bits e fin' hold' bits' H. unfold dpull in H.
  destruct (Z.ltb_spec bits e); [destruct (Z.ltb_spec (bits + 8) e)|]; injection H as <- <- <-; lia.
Qed.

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
(* [comment removed for export] *)
Local Ltac nf :=
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of];
  repeat first [rewrite cpn_in | rewrite cpn_out | rewrite cpn_hold | rewrite cpn_bits | rewrite cpn_len | rewrite cpn_dist];
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of].
Local Ltac fz := nf; nf; rewrite ?Z2Nat.id by lia.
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
(* [comment removed for export] *)
Definition FB (f : ffs) : Prop :=
  0 <= f_hold f < 2 ^ f_bits f /\ 0 <= f_bits f < 64 /\ 0 <= f_in f <= IN /\ x_beg X <= f_out f <= ON.

(* [comment removed for export] *)
Definition CINV (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) : Prop :=
  KR R /\ MEMI (SAVED6p regs0 X) m' (f_ob f') /\ getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  getr R 13 = zw (I0 + f_in f') /\ getr R 14 = zw (P0 + f_out f') /\ getr R 11 = zw (f_hold f') /\ getr R 17 = zw (f_bits f') /\
  FB f'.

(* [comment removed for export] *)
Definition BINV (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) (md : Z) (mg : option Z) : Prop :=
  getr R 2 = zw sp /\ getr R 10 = zw ZP /\ getr R 12 = zw S /\ getr R 15 = zw (I0 + x_last X) /\ getr R 16 = zw (P0 + x_end X) /\
  getr R 13 = zw (I0 + f_in f') /\ getr R 14 = zw (P0 + f_out f') /\ getr R 11 = zw (f_hold f') /\ getr R 17 = zw (f_bits f') /\
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  FB f' /\
  exists m0, MEMI (SAVED6p regs0 X) m0 (f_ob f') /\ m' = brk_mem m0 ZP S md mg.

Definition SIMRES (regs0 regs : bvmap 5 word) (m : word -> option byte) (pc : word) (res : fstep) : Prop :=
  match res with
  | FCont f' => exists R m', msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom) /\ CINV regs0 R m' f'
  | FBreak f' md mg => exists R m', msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) m' s6p_rom) /\ BINV regs0 R m' f' md mg
  end.

Lemma SIMRES_steps : forall regs0 regs R m m2 (pc pc2 : word) res,
  msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R pc2 m2 s6p_rom) -> SIMRES regs0 R m2 pc2 res -> SIMRES regs0 regs m pc res.
Proof.
  intros regs0 regs R m m2 pc pc2 res Hms Hres. destruct res as [f'|f' md mg]; cbn [SIMRES] in *;
    destruct Hres as (R' & m' & Hms' & H'); exists R', m'; (split; [eapply msteps_trans; [exact Hms | exact Hms'] | exact H']).
Qed.

(* [comment removed for export] *)
Lemma slot0_in : forall regs0, In (0, 8%nat, x_wsize X + x_wnext X) (SAVED6p regs0 X).
Proof. intros regs0. unfold SAVED6p. cbn. do 13 right. left. reflexivity. Qed.

(* [comment removed for export] *)
Lemma blk_J5c : forall m regs,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x410)) : word) m s6p_rom) /\ (forall k, getr R k = getr regs k).
Proof.
  intros m regs. clear_layout.
  symex DPImg.psegs fastC6p 4%nat NoDirs NoReads (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|]. intros k; apply Hfr; reflexivity.
Qed.

(* [comment removed for export] *)
Hypothesis WLEG1 : wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x2fc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x314)) : word).
Hypothesis WLEGW1 : wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3bc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word).
Hypothesis WLEG3 : wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) ((waddr! (AddrP.f_inflate_fast + 0x410)) : word).
Hypothesis WLEG2 : wleg2_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Hypothesis W3 : w3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Hypothesis W3C : w3c00_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Hypothesis DO3 : do3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma w3_simres : forall regs0 regs1 regs m1 m (pc1 : word) F,
  msteps DPImg.psegs (mkst regs1 pc1 m1 s6p_rom) (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x418)) : word) m s6p_rom) ->
  KR regs -> MEMI (SAVED6p regs0 X) m (f_ob F) ->
  getr regs 1 = zw (faddr WB P0 (f_from F)) -> getr regs 14 = zw (P0 + f_out F) -> getr regs 26 = zw (f_len F) ->
  getr regs 13 = zw (I0 + f_in F) -> getr regs 11 = zw (f_hold F) -> getr regs 17 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= f_len F < 2 ^ 17 -> srcn_ok WN (f_out F) (f_from F) (f_len F) ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> 0 <= f_in F <= IN -> x_beg X <= f_out F -> f_out F + f_len F <= ON ->
  SIMRES regs0 regs1 m1 pc1 (FCont (copy_tail X (copy_while3 X F))).
Proof.
  intros regs0 regs1 regs m1 m pc1 F Hpre HK HM H1 H14 H26 H13 H11 H17 Hg3 Hg4 Hlen Hsrc Bh Bb Bi Bo1 Bo2.
  destruct (W3 (SAVED6p regs0 X) m F regs HK HM H1 H14 H26 Hlen Bo1 Bo2 Hsrc)
    as (R & m' & Hms & HK' & HM' & A14 & Hfr & E1 & E2 & E3 & E4 & E5).
  cbn [SIMRES]. exists R, m'. split; [eapply msteps_trans; [exact Hpre | exact Hms]|].
  unfold CINV. split; [exact HK'|]. split; [exact HM'|].
  split; [rewrite (Hfr 3%bv eq_refl); exact Hg3|]. split; [rewrite (Hfr 4%bv eq_refl); exact Hg4|].
  split; [rewrite (Hfr 13%bv eq_refl), H13, E1; reflexivity|]. split; [exact A14|].
  split; [rewrite (Hfr 11%bv eq_refl), H11, E2; reflexivity|]. split; [rewrite (Hfr 17%bv eq_refl), H17, E3; reflexivity|].
  unfold FB. rewrite E1, E2, E3, E4. lia.
Qed.

Lemma w3c_simres : forall regs0 regs1 regs m1 m (pc1 : word) F,
  msteps DPImg.psegs (mkst regs1 pc1 m1 s6p_rom) (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x478)) : word) m s6p_rom) ->
  KR regs -> MEMI (SAVED6p regs0 X) m (f_ob F) -> f_from F = FWin 0 ->
  getr regs 14 = zw (P0 + f_out F) -> getr regs 26 = zw (f_len F) ->
  getr regs 13 = zw (I0 + f_in F) -> getr regs 11 = zw (f_hold F) -> getr regs 17 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= f_len F < 2 ^ 17 -> srcn_ok WN (f_out F) (f_from F) (f_len F) ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> 0 <= f_in F <= IN -> x_beg X <= f_out F -> f_out F + f_len F <= ON ->
  SIMRES regs0 regs1 m1 pc1 (FCont (copy_tail X (copy_while3 X F))).
Proof.
  intros regs0 regs1 regs m1 m pc1 F Hpre HK HM HF0 H14 H26 H13 H11 H17 Hg3 Hg4 Hlen Hsrc Bh Bb Bi Bo1 Bo2.
  destruct (W3C (SAVED6p regs0 X) m F regs HK HM HF0 H14 H26 Hlen Bo1 Bo2 Hsrc)
    as (R & m' & Hms & HK' & HM' & A14 & Hfr & E1 & E2 & E3 & E4 & E5).
  cbn [SIMRES]. exists R, m'. split; [eapply msteps_trans; [exact Hpre | exact Hms]|].
  unfold CINV. split; [exact HK'|]. split; [exact HM'|].
  split; [rewrite (Hfr 3%bv eq_refl); exact Hg3|]. split; [rewrite (Hfr 4%bv eq_refl); exact Hg4|].
  split; [rewrite (Hfr 13%bv eq_refl), H13, E1; reflexivity|]. split; [exact A14|].
  split; [rewrite (Hfr 11%bv eq_refl), H11, E2; reflexivity|]. split; [rewrite (Hfr 17%bv eq_refl), H17, E3; reflexivity|].
  unfold FB. rewrite E1, E2, E3, E4. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wplace (x : ffx) (f : ffs) : ffs :=
  if x_wnext x =? 0 then
    let f := fset_from f (FWin (x_wsize x - f_op f)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      fset_from f (FOut (f_out f - f_dist f))
    else f
  else if x_wnext x <? f_op f then
    let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
    let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      let f := fset_from f (FWin 0) in
      if x_wnext x <? f_len f then
        let f := fset_op f (x_wnext x) in
        let f := fset_len f (wrap32 (f_len f - f_op f)) in
        let f := copy_op x f in
        fset_from f (FOut (f_out f - f_dist f))
      else f
    else f
  else
    let f := fset_from f (FWin (x_wnext x - f_op f)) in
    if f_op f <? f_len f then
      let f := fset_len f (wrap32 (f_len f - f_op f)) in
      let f := copy_op x f in
      fset_from f (FOut (f_out f - f_dist f))
    else f.

Lemma win_sim : forall regs0 regs m F,
  KR regs -> MEMI (SAVED6p regs0 X) m (f_ob F) ->
  getr regs 7 = zw (f_op F) -> getr regs 27 = zw (f_dist F) -> getr regs 26 = zw (f_len F) -> getr regs 14 = zw (P0 + f_out F) ->
  getr regs 13 = zw (I0 + f_in F) -> getr regs 11 = zw (f_hold F) -> getr regs 17 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  1 <= f_op F -> f_dist F < 2 ^ 17 -> f_dist F = f_op F + (f_out F - x_beg X) -> 3 <= f_len F < 2 ^ 17 ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> 0 <= f_in F <= IN -> x_beg X <= f_out F ->
  window_ok X ON WN F = true ->
  SIMRES regs0 regs m ((waddr! (AddrP.f_inflate_fast + 0x2d4)) : word) (FCont (copy_tail X (copy_while3 X (wplace X F)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_7p ()) [] "#@w/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1=Q1<g003LQ!ss&!sU$O1pB1000S1>g003nS1?g005CS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg006Np,1sp,1cp,1rO3S1Ag007WS1Bp,1sO1g0092S1C!s4+:NS1Dg00;[S1Eg00<iS1Fp,1Sg00>8!sM%O4S1GQ1DQ1EQ!sC+?S!sC,Hf2O<S1Ig00@oS1Jg00B8S1Kp,3mem!u'$g00C?S1Lg00DQS1Mg00Dop,1cO1O2S1N!uK/P0g00FIS1Of4Q1AO2f2g00GTS1Pf1O1O:g00HhS1Q!v]%IBS1Rf4g00JCS1SQ!wg$JfS1TQ11!s%$!wX&UO1S1Vg00KDS1Wg00K`S1XQ15Q1VO2dO3S1YO2g00LCS1Zg00MGS1[f2!w[$3Q!t>$Q1Rf5Q!t4$Q!t/,2!t5/\O1S1]!s2%^Q1WQ!t2&^!t2$O2Q!t&$N[S1_f3!t&36!t&-2Q!sm'`!sm-`!ty&a!sp'P1S1bf4!sp37!sp1!us$cO1S1d!ss-d!ss&e!ss'QFS1f!wJ'QcS1gf5O1O2!t&18!t&-]O1S1h!sz-h!u^,Q!sr$I0g00S8S1if6!sr59!vl1!|q$jO1S1k!sz-k!vZ0TLS1lf7!uh3:!sp18O1S1mO1S1n!sp-n!sp0UbS1of8!sp3;!sp1!xG&p!sm-p!vW&qO2Q1Rf<Q1qO2!si/<!si-!~i$r!sd-r!sd&s!sd%=Q1sO2O3g00W8S1t!s[$3O1Q1[f;O1!zR$WTS1uQ1_f<!}n$X0S1v!xJ'!tn&w!uT$S1xO2!tV$MQ1_f=O1Q1fQ1[f=!s_%MS1yQ1g!s5'jQ1AO1S1zO2!tQ&Z?S1{Q1tQ1pQ1bf>O1O2Q1u!s2&Q1xO2O2Q!sI$g00ZZS1|Q1lf?!sN+!s2$Q1vQ1wQ1o!s?%!sZ,Q1|Q1of@!sU+!s2$!uA$:O1S1}!sQ2ifA!sQ%t!s2&Q1LQ1Mg00[8!#3G+~!s\%tQ1zQ1gfB!sY%Qg00\QS20g00]1Q1AQ1N!se+^>S21!#4s%2S22fCO4g00_XS23O3p,6Hwin_b!vf$!t\&f0O2S24Q1uf0Q2!uK1g00`8Q1MQ!s{'f1O3S25!u\%2!}?+2!u^$!s$$2O2!#89$i201ipB11!tx$aJS26g00amS27!x'$gfEO1Q1bfE!uN%NO2S28Q20Q!sW$bJS29g00bg!x;%2:Q1|O2S2;g00d>S2<Q27Q1[fE!xb$d\!sM&=O2!sj+f3S2>!sJ&!t8+S2?Q!tQ&yQ2=!sE&O2S2@!s2+!u~$!sL&2@!ts,22O2n010!s#$20000!t<'Q2>Q2:!sg-!tm-!sl$=Q2:O2S2A!sX/1y!sI'!sC%B!t9-<!tt-A!tt-CQ2B!tp+!tI/y!sc&!sF$S2D!u8%2:!sQ$S2E!s4$D!u::!ua%C!ua<1!ua/!v_/!uj,S2F!v_9F!v_?!t21!s401S2Gf1O3!zM$Q!tH$8Q23!#4@$20Q2G!s4$!zn&!s9%!yr'F!x`%F!yr+!s_0!s%%;!wl,FO1Q!yQ,!wa$[!sj0S2H!yL3!s>&I!s2+!uk0I!tM,!yLGF!yL1!t^$!yA6F!yA+J!t--!yA4!ti&KQ2JO!yA<!sr$JO2S2LO2Q!y6&L!y6@K!uK<!y60H!y63!t^&M!vI9M!vI?!y6?!xB$g00fPS2NfJfIfHQ1SQ1;!#4F,!#@['!s2+1!s;77O1S2OO1S2PO1S2Q!#4|%!s$$S2RO1S2S!s:1TQ1WO3S2Ug00gcS2Vg00i:S2WQ1Ag00jSS2X!s1%knS2YQ1AfG!#9&$O1O5f0!zp3H!z+%H!zpJI!zp7I!sj%I!w5%Z!zp3!s>&[!s2+!wM0[!sa+!zpHI!zp1I!zp:I!zp+\!t--!zp4!ti&]Q2\O!zp<!sr$\O2S2^O!zp+^!zp@]!uK<!zp0Z!zp3!t^&_!vI9_!vI?!zpDQ1M!#<o&!xq&f1f!t[$!sC$tf2f!tK$`!#MJ%2aQ1t!sI%S2b!s[,!sM$!s[$S2c!sR%Q2cQ1tf3f!#<u'g00mA!sc%f1n20!t]'1!tz$000i211mpB0121i221n!s1$2S2d!tu&2apB1121!s+$2S2ef0!zp&K!z+%K!vI%fQ1Nf2!u7$Q!s3$O2g00map,2fx!#ML,p,2ra!#O9-!#Ob:p,1CfMQ1[fLO1fNfKfIg00nlS2gQ1wQ!#OW&O2S2hQ1uQ1|Q1wO2S2i!#BE&!sH+!sE'v!s_3j!vE'S2k!s/'l!se'!ss$mg00oTS2ng0100S2o!si/f1O3pB!vd%32Ha!vZ$3S2pQ2mQ2n!so&!t4,!vb$3S2qQ!u:&T!#4=,U!#3^$r!s,%sO2S2tQ!uC+2s!u=2!sH%u!u7,v!s/'w!tL&!tz%2s!tt,!tn'x!tn1u!tn3y!tn-9O1S2zO2S2{!t\-z!t\3!sH$|!t\,}!s/'~!t\1z!t\430!t\1|!t\231!t\'B!x#+32!tZ,!s=,!xU1!sT-3!tf+34!s/'5!tf0!sT'!tl56!tl0!sq,!tl'7!tl%g010TS38!tC,9!tq,!s=,!tq0!sT/:!tq,;!s/'<!tq0!sT'!tq5=!tq1:!tq3>!v_'nO2S3?!vY-n!t`,x!tO,@!s/'A!vB1n!tI5B!tI0!sk,!tI'C!tI'ofX!#6-$!tJ+ofY!w{5ofZO!#Jc,!s+%!tT1of[!u{5!tU1v!sO,!sr0!sO$!t^%}O2S3D!t]-}!tY3!sH$E!v4,F!s/'G!t^1}!v45H!wW1E!v43I!|n,2rO1S3JO2S3K!yG-J!yA3!sH$L!t\,M!s/'N!y;1J!t\5O!t\1L!t\3Pf1g011lS3Qg012Fg012lQ!#5X%!wy$eS3RO1S3SQ3Mf4Q!s3%TQ3Ff7!s3&U!xD,`!xD7a!wP/f:!s\&VQ3@f=!s3&WQ3;f@!s3&XQ34fC!s3&YQ2}fF!s3&ZQ2vfI!s3&[Q2kp-0!#<@&!s%3g013MS3\g013mS3]g014YS3^g015ES3_!sI%5nS3`!s1%6WS3aQ!s%7g0176S3bO1O1S3c!s,%dO1S3eO1S3fO1S3gO1S3hO2S3iQ!t''7US3j!s1%8>!s-&_!#X,$2S3kQ!tH$Q3fO2S3lO3S3m!sa%!s?'eO2S3n!s4'bO2S3oO3S3pO3S3qO3g019=S3rO2S3sg019iS3tQ3]O1O3S3ug01:IS3v!s8$g01:iS3w!sq$!s+,g01;GS3xQ1MO1f8!sA3eS3yQ1Mf6O2S3zf8Q!sP&O4S3{!s5/O4S3|!sf1Q!sa%2O2S3}!sR/!sM,!sG$3O2S3~!t&040O4O4f1Q!t~4Q!ty4!sj$8O2S41!sj12O4S43!tb87O2S44!sU15f8!sD&5O2S46!tP$8!tD@4O2S47!sm18O4!v+$49g01<CS4:!sA$g01<aS4;g01=ES4<!s;'>0S4=g01>OS4>Q4>g01>oS4?g01?OS4@Q!sQ&Q4=Q!sG$Q!sB$@3S4A!wj%@^S4BQ1MQ11Q!#\+%4Cg01AAS4DQ!sA,2Q2OO1S4!#T^$4FO4g01AhS4GO7S4Hg01BHS4IQ4>O1Q4;!tG:BjS4J!sB7Q!tz9Q!tu'CNS4K!tZ$|O2S4LQ!tk212!#dZ$4MO1S4NO1O2O4Q!tk%Og01D1S4P!t07f:O6S4QO7S4RQ!u6A!tr@!t\'2Q!vA'Sg01DUS4Tg01E<S4U!sL-3O2S4Vg01E_S4W!s?$FQ4CO3O3!u,+X!t]aSg01FBS4Yg01FiS4Z!s<$!vb%wO2S4[Q10Q1m!~L$4\!tE+]!tEa!t/%T!#4U&4^!wp$V!t,+_!t,a!xg2j!t3%`!t,+a!t,m2!t,$S4bO2S4c!t0+d!t0l4E!zc-e!s},J!s}YY!w,/f!sVBV!sV$!xd,gO7O8!s$1g01GL!sj,?O2S4hg01Gnf0f2Q3!#PZ$3O2!#Pe$g01H`f0f2!#Pg%dg01IL!vh$|f1O3O4S4ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__p!t>%?!#>\=Q1tf4f6O2S4j!#j,+8O2S4kf9O2S4l!#n2$f7Q1ff2Q1yf8f6!#mk$S4mQ1uf8Q1xO2S4!#B<$!|@%!#8b$oQ4k!s%&1{!#AE$f8O2Q4n!#F[0!s+J127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0!#nJ%hO1!#F^%!s2&g!s,%_!s,%z!#R-'!#Lu'!#K3'Q1[fhO1fUfWfZf[f\p,:Hdistbits0p,9Hlen!s2&6H!s/$OAi2@7__arith!xq$@i2A7__sat82!s7$Ai2B!s7&0!s7$Bi2C!s7%78!s7$Ci2D!s7&6!s7$Di2E!s7&4!s7$Ei2F!s7&!s{%Fi2G!s7&!s{%Gi2H!s7%6!s{%Hi2I!s7&!s{%Ii2J!s7&5!s7$J!s='K!s=&7!s7$K!se'L!s=&9!s7$L!t5'M!tF&1!s7$M!t]'N!s=&3!s7$N!u,'O!s=&!tA%O!s+$Di2P!s=&!tA%P!s+$Ci2Q!s=&!tA%Q!s+$Bi2R!v^&!tA%R!s+$AOCg01IkS4pQ!$&j%{g01JES4qQ1Kg01KHS4rp,2fxfO!#dY%2T!#wk&;Q2TO2dO3Q1<efNg01LIS4sO5Q!sZ'0g01MTS4t!#^d%MO1O2fNQ4sO5O3Q16Q15O1S4u!#y&+!#]M$4vQ1RfPf0O2O3i2S1r!za$SO2i2T1R!}a$TO2Q!u/-Q!u&$!tI+PQ2UfOQ!t]1Q!tX+N!tX$O!tX'!tP+!tG%Q!tG%S4w!tE'!t@%Q2NfQfPfOQ2UQ2VQ2WQ1AQ2X!s+$YQ1AfN!#f10!tg6RQ2UfQ!tg<P!tg$Q!tg:S!tg%!td'!t+5SQ2UfR!t+11!t+,Q!t+$R!t+41Rf2!w?%xQ1RfT!t5/Q2NfUfT!t%$!uk9R!uk0!t_1UQ2UfT!t_13!t_,S!t_$T!t_75!t_%yQ1RfW!t_/g01N^g01O@S4z!#3}&|O2g01PYS4{!#~7%!sB/3S4|Q29!s:02S4}O2Q4}Q20Q4{Q4|!#j[-f1!#hz+YO1g01Q<S4~!#Z6'!#je-Y!#c_$YO1O2S5!#kj'yQ!sV'!sK&O2S5!s2,!#gH-5!sg,!#hm7S5!t@-!u;,!sp+!tx-Q1f!tF,!sQ'O2S53O!#k33Y!sI24!tT-!#k9,53!u7-5Q54O!#k92!ta,y!si&!sL$S56!uY%!sF+22O2S57Q27Q56!#kP>55!v0<!#kP-!w40!v63S58!w498!w4?!t81S59!sE0!#kY%!{K1\Q2Uf[!{'$S5:!s=+:Q20Q1<f2!#sl9!#sZ-!$;A'1Q!#sT&S5;O1S5<O1S5=O1S5>!#sX-O1S5?!#sZ$5@!t7%!y33Z!uX$!tJ6!t5%!#tO05A!ss&B!sX4!#um-1Q!tZ%CO1S5D!sh1E!sh&F!vo1S5G!va1!vI&O3Q2Nf^f]!v^$!#3a30Q1?f3!s-%!|w%g01RUS5Hf[g01SnS5I!|s3[!xe%J!s,%KO1S5LQ1bQ!s1%MO2Q5Hg01UGS5NQ1Ag01V^S5OQ5Kg01X6S5P!{V$MQ5LO2O1O!zl$Qg01YGS5R!{D$gQ5QO1Q1_!s-$!sL%Q5K!yL1!u+,!wV/!tl&S!uJ2Z`S5TQ5Hf[Q!uH%!|~%[!t+'S5UQ!tg%1[Q5U!}j0!sF%VO1S5W!u_$!s1$X!|-%!tP3bQ5HQ!uo$Q5OQ5V!s|&5XQ5W!ue'!tQ$|!s}%!|0%!sZ0TQ5Y!#39/Z!ti'bQ5Z!u]$!s-$!v\,[Q!vW,[!vW&!uQ+Q5Y!#uG15V!vh;1[!vB/!vv4!t]%\O1S5]!t\$!s1$^!u73\!uk'^Q5]!tt,_!tt-_!tt&_!tt,\!#wK>!s41!#;P&i2U4Hms!#u^$Ui2V4Hwok!s4$Vf1!#9d+52!#3X-!#3D/5@!|8-6!#81%[O1!{Y+O2S5`!#7{,!sD%1b!v0%!#5D&J!vB+!#5[/J!sO-!#5[3S5a!$/q05`!$#F-5a!$/q7[f\!tl0!$#y5>!sL'1bf\!tt-!~#2!sA$S5b!s2+!u10b!sd-!u14!tC%2Nf`f_f^!#3`:!yh,]Q!#3N4]!yh,cO1S5d!yh$!s1$e!yh3c!yh'eQ5d!yh,f!yh-f!yh&f!yh,c!#:o2!#Dc+!vm-^!vmH!zo$bf!zn$S5g!vp9!sD&h!s2+!vp0h!sg+!vp=dQ!#}c$[fa!te-!#}Z&!s=2O2g01\7!#}d`cQ1[fb!uT%bO1fBg01]BS5i!$O'?Q1A!#QO+!#Qa+GQ1HfdfBQ3tQ4uO1S5j!#Wv$g01^SQ5!#\E$5kfa!#E]%!s@$_cS5lf0Q5j!uH$`jS5mO3S5nf?f1O1i2W2_HpB012Wi2X1k!s1$XOAf9!#E]%!$?/$3eg01aJS5o!#F\%d!$FZ&V!#;{%pO2!sA$QQ1<f0Q1ZQ1[f!#mN$5qO3i2Y1b!t'$Yf_Q1RfBQ5pO2f=Q5pO1O6Q!t$5`!t$&r!t$5b!t$%O!#Y?$Yf]!sx&r!sx%r!sx$2hQ2lQ2pQ2qQ2tQ2wQ2xQ2yQ2{Q2~Q30Q31Q32Q35Q36Q37Q39Q3<Q3=Q!#y7+ofl!yj%!#wl,m!s8$!#rN1n!wC%s!#wo@o!#woJo!su%t!#wr13?Q3AQ3BQ3CQ3DQ3GQ3HQ3IQ3KQ3NQ3OQ3PQ3SQ3MQ3TQ3FQ3UQ3@Q3V!u3,w!u37x!~R%!u&&3WQ3;Q3XQ34Q3YQ2}Q3ZQ2vQ3[Q2k!#\8%!#q%%Q!#pw%!#m8&}f1!#m-,5uQ!#lx%!#bTXV!#c^0!#er$5v!#a5&5w!#c[C_!#b~CfQ5w!#a|$Q4hQ4ipB212!#Yg$!#WU$!#_g$!#__$8S5x!#_1+0f!t^$y!#^H-!s8$z!#^?+2O2!$4O$3O2S5{!#^H3!#]|'S5|f0!#5F/~O1fLfrO!t[%@!#X?$!#X\$!#Xy$!#Y>$!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s2-K!sD-L!sV-M!sh-N!sz-!#ZL%!s+$!#ZA%!s+$!#Z6%!s+$!#Z'%!ul+!#5K%!uq$!#5W&2=O2O2e!}J`!{d/!}V+!}/&}!}Y0o!{L7p!sP%~!wK1S6!}\4q!$,J561!}_9q!|I/!}\%S62!}SK!u#+v!u#7!}b$S6!$1C+64Q3V!~0$!}Y?!#g$>3\Q3]Q3^!#|b0gO2S65!s:'j!s+$kQ3nO3!sN1dO2S66Q3oO3S67O3O3Q3rO2!~l'O3!~n+49!~YDH!}tD!#u1D!#stD!#rwD!#q3D!#pKD!#on,g!#nF$S6!#nQ'!#3_F!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?S69!xO?4jQ4lQ4mQ!#kh%|f7O2S6:Q!s%%1uf7!#l0$6;!#k=4S6<!#kR7!#kX[S6=!#k['~O!#k[$S6>!s5+g!s,%_!s,%!#k^B~O1fkfmfpfq!#k\E!#60$!#66~!#66j!#5jj5}Q60Q61Q!#4/L!#3XHQ!#>06yQ1Mf1O2S6?!~JD!#xkV!#}&$pO2S6@!#|}/Q4gO7!#yoc!#}v-6A!sz$!}aCS6!#?r$!$dG%f0O2!$a<$!|_%CO!$a?+!v7%DQ1uf!$d\$S6!$:s07S6Ff0Q1b!{<$oO!#r1$!zl~!zlkOH!#ns=C!#_a%5?!#pr+5?!#pr+d!#mM2!#a,'!#JJ$!#IO&2S6G!#a-;11Q!#b$36H!t?,6H!t?+S6I!#aC6!#c835;!sl%J!s,%K!t&1L!t&-L!t&-M!#Y/0!uT&!#Vs%@!#OI[0O<S6N!#W?%!#M%$0!$m_,3O1!$m\,!$-2&dO3S6OO2S6P!$q&'WBQ!$Wq'!vt$O2O!#Xb&u!w85Q!t>,1!$ob02Q1\O1S6RO1S6SO1S6!#vB'5Q6!#vB$S6UO2S6V!#O_%d!vY%WO3!#Jt%!#QI&Q5lf0Q3\Q4uQ6O!s/'UQ5jO3S6XO3O2Q5mO!$pT,!$U4$6YQ1RfEf1O2O3S6Z!|Z-S!#qu%!#u;%!#vU?DQ5@fe!zE?d!v3%d!#Bp$!yS$!yt$O3S6[!s7'L!s7&\!#Vg0!t$&!w&%!x2DO3S6]O2S6^!wy8d!wy7!tl1!wv36!$_K%6_O2S6`!wR&e!#S1&!wO=]!s/'_!wO&aO3S6b!wR&S6c!t:&!wL%F!wX%d!sz'!wL7Q2Nfgfffe!#]WDd!#]W5!us%!t5$eO1S6fQ1bQ!s1%g!#]W16e!#]W%6gQ6f!#]W'6h!#]W+6!$+,$!s-$!#]W%6e!#]W<!yN6FQ5@fg!yN?f!w`%f!u'%iQ6[Q!y54g!y5:!xp:f!xp7!t61j!sh'!x['g!}/%k!x^/!x,2H!x,%l!x,9!ur5GQ5@fh!#}&2!ur/g!tb%g!vx%!uo6h!#5qh1O<S6m!|e01Q!|R%n!v`8g!v`7!t|0!#3m+Q!|D%o!vg&h!|D3!vd+1Rf3!va%pQ1RfI!#4B$!vj5Q2Nfkfjfi!{iEh!{i6!zj+S6qO1S6r!{i$!s1$s!{i3q!{i'sQ6r!{i,t!{i-t!{i&t!{i,q!{i<!xo1IQ5@fj!$%:2!xo/i!vq%i!xo<j!xoi4O<S6u!xo04!xo&v!xo8j!xo7j!t|%!#d_$6w!sr,5!xr&x!xr&k!|[%y!xu;6!xu%zQ1RfL!s2%{!xx8!ula5O<S6|!ul05!ul&}!ul8k!ul7k!ul%k!{]16!ui&~!ui&l!{]?7!uZ$70Q1Rf!#Is$71!uf5Q2Nfofnfm!{^El!{^6l!{^+72O1S73Q1bQ!s1%4!{^272!{^&74Q73!{^+75!{^,75!{^%7!%41&2Q72!#8I<!wk]7O<S76!wk08!wk%77!wk8n!wk7n!wk%!#]l$78!sr,9!wn%79!wn&o!zY$7:!wq;:!we%;Q1RfP!s2%<!wq6!t}/9!t}&=!t}8o!t}7o!t}%o!yj1:!tz&>!tz&p!yj?;!tk%?Q1RfQ!s2%@!tw3Q2Nfsfrfq!yhEp!yh6p!yh,AO1S7B!yh$!s1$C!yh3A!yh'CQ7B!yh,D!yh-D!yh&D!yh,A!#ud>!u^&!v|&E!v|8q!v|7r!v|%r!u1%F!sr,=!w#&G!w#&s!x{%H!w&;>!vv%IQ1RfT!s2%J!w&4!tE+!vT$bfs!xC1>!tB&K!tB&t!xC??!t3%LQ1RfU!s2%M!t?1Q2Nfwfvfu!xAEt!xA6!#:d'S7NO1S7O!xA$!s1$P!xA3N!xA'PQ7O!xA,Q!xA-!$/8%7!$/8+7N!xA=!vD$u!vD%u!vD1@!vD&R!vD&v!vD?B!v8%SQ1RfX!s2%T!vD1g01ahS7UQ1[fw!t?%wO!#z:$bJS7V!tZ&!sA/Q1t!s2&!s@&O2!#=;%!sL/S7WO3!s>&x!s>%x!sQ%0Q!s}+y!s?%y!sW%X!t$&!s<$[!s<'YQ!$>s1!#}R6{!sR%Z!s2+!$;N$7[!sU&7ZQ1b!s@0\!#}X6!$9k25@f}!$9k$7]!#Hx,2!$9k%!#?n6}!$6x+p+01Ap+01@f~!$6~=!$%b/Hf}!zK6}!zK,^!$2m'f}!sC2O2S7!$0u,7!$0u%7!$0u+7^!z29i2Z4Hms2!y&$Z!s+$Vf1!wk&z!wk%z!xj%!wR$7[!vN/!v:06[!uy-!$%G&!wv4~!uC%`!s2-aQ22!$%a&!s3$O2Q5oQ1?Q5Tg01bnS7b!$9H$d6S7c!}q$OQ5H!w#$!vR5!s=$!uo%S7dO2S7!#O+&1b!sB&!sL/S7fO1S7gO2S7hO1S7iO1Q7hO3!$FG$7jQ1?!xA&Dp+01Cp+01B!xD65Hf0!wJ+f0!wI$f0!wi,!t_%kO5i2[1fpB012[!u^$M!vE$gQ7hO1g01dVS7lQ!u^$!ts'1S7mO1S7nO2S7!sX$!t_IQ5TQ!vZ$!su,A!su%p!va,A!va9A!v;%qO1S7rO2S7s!vd0A!sO3t!s,%uO3S7v!vZ&w!v-%f0!zL$v!v&1O5i2\1z!v#$\!v#'_!u|$S7x!u[N!t5'!ve'uO1Q7lQ7pO1S7yO2f0!tE1!t@07f!vmX!v^$7s!$MR$!ud$!tR/!v?'7yO2S7zQ1_!vG+!tW<!x\+!t^_Q7tO2S7{!tb=!#h%$!t^AOQ7eQ7fO2Q1?p,6WLEGW1Q1O!tb$Q1AO2!tb$f0Q7pQ7qfJfBf~Q3Qg01e6S7|Q7rO2f>!uO0!yF$M!#:?+KQ6_O2Q1Z!|1$!$0;$\S7}f:f5!vX$g01fOS7~!sf-!$0Dfp+01!%5=$80!#}o-p+01LO1O!#{q2p+01M!sV%1!#}u182!#}u1p+01N!#}x58!$0Y8!sU&O2S84!#}~185!$0_dp+01V!uH:W!xe%!u?'6!#q[T!#qQE!$/I+6A!#ogC87!y5$!$-n+0O2Q6D!v4-7S88f0!x}&]O1p+01Q!#oD~!#oDq2!$9@-`!#f1&d!#e,$89O2S8:!sD$Q!$9C+!%^&$!}t&B!}f&!$9P%S8;!sv+p+01CQ89O2Q8;fzQ8:f[Q89O1O6Q1RfJ!sA$S8<f9Q89!$n%%5lQ89Q6bO2O2S8=!tn$!}U%8<!tK5!#33%S8>O3e!}},JQ1eO2S8?!sX1Q7{O1S8@!t~%eg01fmS8Ag01gXS8BQ3aQ3bO1Q7p!#E+%!xc%g01h2S8C!$1`$!tE+S8DO2g01hOS8Eg01i4S8FQ1MQ8BQ7lQ1tg01iSS8G!s~+!#j$&3!%\V$!$v='8HQ7pQ8Dg01j5S8I!sk$!sq$1MQ7cQ1Mf0i2]1x!w%$]!t+$MQ!t_$f0!#hN%]S8Jg01jZS8K!#53-!s0+!tC&!u6,O<S8LO<g01kGS8M!uT4Ng01kiS8O!#M?&!sF0!w3$MQ8D!s;-!$J=&t!tO/|!sR0|O3!xH%PQ!vo/!y[$S8!$Av$!#6Ni!#5v%R!#6N2N!#4+9O!sV%S!#6N2T!#6N5P!#6N6U!#6N;P!t%%V!#6N2W!#6NhX!uH:!$^R$8X!#6Q+Y!$5`C!$0:8!$5]166!$5>&mQ3o!$5->!%0j<6!s<046f6!%1s,!s2-!s4%!sg/}!s7,z!sP/S8Z!sS/~!sB1[!%2L0!tT3!s6247!sd1\O4S8]O4O4!#9WAg01lCS8^!$+Fl!$~3$S!$+;'!$D1BT!sS,S8_O7!tDYSQ4DQ4L!tD+!%/}88O6S8`O7!$,v-;!uqp!$FO-1Q4MO1S8!%>&$!uY'b!tk;9O6S8cO7S8!%'Ta!%-\$!wH,!$;g~!$;g4_!$;g%8e!$;ei?i2^4__p!#9/$^S8f!~V<!#8K,f4!#7o&f0f4O3S8g!#8=&f4Q1|O2!%%0$!#8P&|f6O2S8hf8!#<;/!s<%iQ8h!s%'i!#6m-!s+>!$<=H?!s+$^S8j!$<7&p+01_O!$<:%8k!u:&L!$s+$8l!sH/[!s0+!$<F;fLfMp+01Np+01S!$<EE>!wd$@i2_!$}#%!$~'$_!#Bd,Q!#C0,!#CB$!#CT$!#Cf$!#Cx$!#D2$!#D>~B!#F&'_i2`3z!%%$%`i2a3H!s3&aO4Q8AQ1uQ7yQ!%v2$uQ8D!s1%8E!yO'u!y<$!#@<%!s4$!%=6$lgS8mQ1u!$~3%8nO1i2b1y!sP$b!#@V&oQ7yQ8DQ8I!#A<+1MQ7l!#A/$!t#,!s1,8F!#@n%7l!#X'$!sr'p!#B8$Q8LO<S8qQ1xQ1x!#AB&xO2S8rO<Q8NQ8PQ!#?ed!$N/6!#?A'!#?n2P!#=L9Q!#=L$!$Xh@p+01R!$XkI!sR&O!%Q_2!$N2Qp!#N`&!u&6X!t,/S8t!$N5I!s%+!#4%5!#?\5!$N0'lQ67O3S8u!#?_3S8v!#?bE7!#?b27!#>&-w!s5/O4!sT23}!s7+44!s_1xO4S8y!sV,~!sE1z!#?h77!tj@3zf4!#AN,!tg0!#?tEQ!#?oP8cQ!#>p?Q!#?dG!#>s&S8{O7S8|!#;yE!#?qBY!%CT+2!#Gs%}!#<}J!ua:!#>u;;O6S8~O7S90!#@cZ!t#9<O6S91!ucA8}!%BQ092!uX-!$S%$S93!$S+m?!#>C$i2c4__p!#Ts$ci2d4__p!%A^$dS94!}bE8OQ1{f7Q!#>T%f8!#>j&!#<V$95O2S96O2Q1uf5f!s/${Q4kf;!sU%=Q4nO2Q!$SVk!#>E%!s+$c!s+$dS97f0Q1!&0q%!#>$%O2Q8k!#Qh+_!#Qh'!#RN,!$pW$98!#>h-b!#>rRfS!#>t'P!#>tE!#='$!#\/$!#>i~!#>ic!s+$`!s+$aO4!#<+_80Q82Q83Q!#bF^!#alF1!#ao4!$kAa5v!$S#099!#3A+!#LPE!%U2$VQ5vO3S9:!sl+;!$k+I9<!uM&2b!#=E&yf1f2O2S9=!$SM0!|P%S9>!#c;-!$x&+jO!#Eu$!$[M~!$[Mj8A!uc$fQ7q!#o:$9?!#wM$!s<+8DO2S9@!s<%!#Eu+t!#Dt/t!#4p&mQ2bO!%O<$!#Eb&9AQ9?Q9@g01mES9BQ!#5R5f!#Ej9!s1/f!sS&3Q!#G/$m!zF&g01nNQ1f!#G7$O4!#F7%!tS%2S9C!uR$q!#F[&qO2!#GB&qOBQ22Q22!sB&2!x[$D!#FKm8RQ8TQ8UQ!#]=^!#\`H!$kHM!#D3-3oO3S9EO3S9F!#\oM!#BM/8Q44O4S9Gf4!#D=+!%eC-9HO4f2!sB'3!sB1I!#CW53!t043{!#C3v!#BlC!%^>'!#h4$9JQ4TQ!$x]'!#[_Y!#5@%!#[_'8~!#[DG!tw@UQ1MQ9:Q5vO3!#[8,7O2S9K!#Cmc91O7S9L!#[Ie!$|9+9M!sua!#]o06R!#]g-9N!#\Pe!tLK4N!tG-O!#:SI!wv'9J!wv%!wk+S9PO!%aT/!$r%p!s+$^!s+$cS9Q!#3BD!#Ek$!#Ea&2f!#na,f!#Co$f9O!#9$+9=f2O2!#^#$!#][&9O2S9Rf<O2S9SQ4o!s=&:O2S9TQ!s%%!sd%1yf7f8O2S9Uf9O2f:O2!#]pI!#F]T>!#Fc4S9Vf0Q8kQ8lQ!#F&0!$s&<22fL!#F@,!#>D'MfOp!#]zN!#F+~!#F+~!#F+~!#F+~!#F+D!%1b,5w!#DtJW!t=&5y!&=f$2!#Di8Xf!#|m&]O1Q1zp+01J!#Df~!#Dfq1!&WW%p!#zj&e!s9&8@O2e!#E,%7z!&UH$9Y!~='!$5V'!#E+$Z!&G&$!#E+<9AQ7zQ9ZQ!#De^9C!tG-!s0,!#cG%!u9,!#DE-1NQ1N!sI'!u:$[!#DE~!#DE~!#DE<!#DH43iQ9F!#aG49\!#D:K9Q3zO4S9]f9!#_Z,2!sR;!s6%yQ1M!#8t$^!s]/O4S9_!s7/S9`!&,D4!ss3!#E;$4!tN0!s{2a!#E7+!sT%7!t41b!st31f5!st9S9c!#a{w~!#DpDTQ4F!#E^`4F!#E^091!#E^dFQ4YQ!#b7L!#AZD4VQ8}O3S9dQ4DQ9J!#A]'e!#c<s=O6S9fO7S9g!#Fhe!wd+S9h!suC!#F-~!#F-32P!#F-,i!#F-N!#YU'j!wR2k!#|N%9l!#F6ti2e4__x!sL%e!s+$!#FD1m!#5AG!#FG$!%P0%f1f6!#FG,6!#FG$:!#FG$u!#E[$!#:S$f2f9!#FO2;O2S9nf>O!#}+/:O2S9oQ!#FQ0f8!#5/$p!#FJ8S9q!#FSue!#FY6r!#FY9!#e]OQ1NfL!#;{%_O1!#ej&C!#FiO!#?I$!#Fi~!#Fix9Y!#@t$fQ8@Q7yO!&`Q$eOB!%+&+4pQ1>!s%$!$zo2LQ6Ip+01D!$zr2!%ne82Q!%lW19s!%20+9s!%20+9tf0!$}x-!$zH$JQ!'$T/Q!'$72!$Nr%FQ1AO2S9uf0Q1P!$Uh2C!tG%vf2O3S9wO1O:Q!$l&-1!$Ci$9x!$Ci1!sQ$2!$g}'!sU,6OO2S9y!sU%!$h^-!$V`1C!#{Q$Q7lQ9vO1S9z!su&!%1G?1e!s/'!%-r&8aO1S9{!%2V+9{!vW%6XO3S9|O3S9}!%1t'S9~!t{&!$|R$Nf1O2S:0O3S:1!}D-XS:!$Rw$!s$$i2f2m'pB012fO!%2+5!y$=MQ6!ud$E!y$9!x_$O3S:3!xO&S:4!xRWG!',a$!xO7!yx$S:5f3O3S:6!xO689O2S:7!xO2:6!xO5!%%C&!xE>D!xE,:!'&{+!%2:?89!xB0!x:$O3Q6aO3S:8O3S:9O3S::!x1':;!x10O!x1%<O3S:=!x11>!x1,!x'1!$YY%F!wa$!}h%!$YY:9w!$YC7C!{/1!$YK%!{;%!$YK,!%1l$!y6=O!y6&G!y6%!xlYI!~@%:?!xo8F!xo%@f5O3S:A!xo1!xe5A!xeXF!xe-@O1S:B!xh,!wv/7@O3S:C!wm1D!wm5!vQ>P!vQ&H!|a12Q!|S+!u2&I!vbOJ!|P=G!v_%Ef6O3S:F!|P42!|P&G!vi3F!#5y72!$wV$:H!vsDG!vs-E!|Z/!vp+1Rf4!{e%IQ1RfR!s2%JO3S:K!w&1L!w&3!{i&J!yW$!vn%!{i;:F!{i8G!tw1!{i&G!{i7!x56R!x5&J!x514!x53!%0d%!x5JL!{q&M!x88I!x8%Nf8O3S:O!x844!x8&P!x83O!{{6v!x-DI!x--NO1S:Q!{{7zQ7!ww$R!ww1!%;>'O!%;@5S!v[&K!v[15Q:3f1!v[/|!v[OM!{j%1!vX6!%KG$:Tf9O3S:U!vX45!vX&V!vX3U!vX6}!vXDJ!vX-T!{`870Q7MO3S:W!vU1X!vS+!{F%!s'$M!y1%!$p3IKO1O1f:!$jd9K!ts+K!{\-K!{\6!&<^2!wy%M!wy17Q:3f3!%9{h8O<S:Y!x`OP!|=&Zf4!xc6M!xc%[f<O3S:\!xc48!xc&]!xc3\!xc5!%3r&!xc>M!xc-[O1S:^!xf7;Q7TO3S:_!xf1`!|;/!vb^9O<S:a!vbOQ!|D%5!v_6N!v_%bf=O3S:c!v_49!v_&d!v_3c!v_6=!v_DN!v_-b!|D9?Q1RfY!#8u$eO3S:f!ve1g!|K0R!uV$!y?%!|KJO!|K$>!|K:O!tz+O!|K-O!#9%6!x1];O<S:h!x1OT!{m&if8!x46Q!x4%jf@O3S:k!x44<!x4&l!x43k!x45!sU$!#>>$m!x>DQ!x>-jO1S:n!xA7IQ1Rf\!xA%oO3S:p!xA1q!{~-!v-JU!{9%9!v'6R!v'%rfAO3S:s!v'4=!v'&t!v'3s!v'8=!v'&u!v'DR!v'-r!{C9LQ1Rf]!v$%vO3S:w!v$1x!{A-V!u^$!xk%!{AJS!uq%yfB!{D:S!t{+S!{D-S!{D7!wOJW!zW&zf;!wR6T!t_%{fCO3!wO4@!wO&|!wO2!sj2!'-'$:}fD!sj$!wh5@!wh&~!whDU!wh-}O1S;0!wk7SQ1Rf`f1O2O3S;!#Sz0;!zh,!tM'A!u=%;3!u=AV!u=$;4fE!u=:A!u=%;5!u=DV!u=,;4!z#81RfC!y|$;6Q1Rfa!s2%7O3S;8!uF19!z-+Zp+01Yp+01X!z-KW!uJ%:fF!z-:W!u&+W!z--W!z-7!u-+!vm&;!vmAX!tI%<fG!vm:D!vm&!#:3DY!vm,!t,+YO!#^-$;>!v|66dQ1Rfd!y8'?!vp1@!y62E!tW&A!tWDZ!tW6Z!tU%B!xU;G!xI%CQ1Rfe!t`%!t]1D!xM&^p+01]p+01\!xMK[!tJ%EfJ!xM:[!u1+[!xM-[!xM?G!v+&F!v+D\!v+6\!w]%!v%9J!v%%GQ1Rfh!v%7Hg01o2S;IQ1M!yi6^!ue%J!%91+^!%918^!uW'Q!%8}'^!sC22S;KO3S;LO!%2u,!%$F/!%7\$S;M!%2{';Nf5!vz%Q;K!%82$;JO1S;OO2S;Pg01oNS;QQ1AQ;JQ;KO3!%%H'1RfI!|F&R!|F/;P!vI&!uj%!vi/_!vi%!tl,1RfK!sj&S!}20!x\'`!%-t$!sx%!u&%!$JY'_O1Q!%4z'_!%4zmiO!xC$T!$db2jO!$b^8k!sV%U!#oM0S;V!$de5l!$}R5;W!$dh;l!t%%X!$dk0S;Y!$}Rg24!uH92!#c&$!$e$&;Z!$3-A87Q!%3N+2;!%3N$!%{l~!%{lr!%1^;f!#rP+!{&-2!{H<`!{H6LQ6]O2!#4&C!'8R%!%B8%!{S'3!t#,!{S,`!{Sn!{;%!{P2k!y--!z;0!$lz8m!$lzMm!{8%[!{81!{5i5!{5:6!{51\!{5P<!{5$20!{5~!{5}!%DD$!z=G`!vB%!s401O3g020ZfHfL!%}>?MQ9tfI!#Zb00!&'R61Q12Q!&'8$S;]!#<H%1S;!'v4';Q;^!#x1+;_!s|&O!&p{,!&sb$N!&pr,XO!&#3FNQ:3fJ!ts9!tO$O3S;`!sH&!t?5O!t?7!#@w%fp+01ep+01d!#@wJcO1O1!#>5+c!#>58!#XA&!#>5,c!sC1S;a!%MF;!sQ2!#Ab%!sz+!#Ab-!&z27:3fL!vN3;`!s:&!v@%!&yj%XO!#ef5QQ:3f!#`h11Q;`!s:&!w%0xQ1RfR!w%/!vy&jp+01ip+01h!vyKg!vy1g!vy9g!vy5g!sC1S;b!vy<!sQ2!vy&g!vy6!#hr2:3!&~#23Q;`!&}s6yQ1RfU!v2/g021nS;c!s^$!&]>[Q!u0&!%vW$!s0&f5Q!&]?]Uf5Q5jQ5kfIQ4uQ5nf2f1!$cU%W!s+$XOA!%Hy+UQ5pO2S;d!s6$Q!&\2,p!#9t%!%Ha+;e!s^,s!s^&fQ!s<-p+01J!s?&g!s?3l!s?$Q;!}S$gQ;!x'$E!&\t&;ffbQ5p!%I4+5p!%I4%O2O6Q;df<!sE3::!#H9$h!#6d$Rf5!tI&if0!&]s3UQ5rO2S;j!u^3b!u^6k!u^0!s^$lQ!s<-!u^&!s?$m!s?3l!s?$Q;kp+01eQ;m!u^&!&^Z$;lfbQ5r!u?-r!%Kl&;n!ua%jf<!sH3!ua'o!ua-!tL$pf0!&_\n!#E`+2iQ;\!#?M:27!#?ML27!#>1-!#?Jn!+%'+!t?1!%d#$;q!tB'!$rg~!$rg:!'A%$!$a_+;r!$A1C!&^rC6AQ5wO7S;s!$@%JS;!$o;&1u!&^u%;uQ!&^f%t!&^f%S;vQ!&^`?;wf0!|6%2F!#6j&2FO1fzp+02:!&^g~!&^gq!%7:u!#FP$!#I+1!{Z%!zY68!{r2!|l99!|lN9!|l7!%77S2>!u#:?!t,/S;x!&^FM!%_:U!%/mO3O6!&QH1g!{|H?S;y!$H5&{f1Q6CO2Q6E!{_4?S;zf!%+W/2!+'+%!s2'!xX%!$^/~!$^/oOF!#Ha=6Q;_!'=V2!#JV41Q!#JI-{!#JI,{!#JI,|!'>#+!&H]7aO2S;!$&C$y!#<o+!#?Y,2O1S;~!#B`'!$<F01a!&GQ$<0!$;w&<1!t,&!&BE$8!#a43!$-&%!#K`E7Q;`fS!#K`9!$=O$S<2!sH&!uV:5rO2S<3!uV0l!uV+!#\6$<4O1S<5!uY:5r!uY&6!uY+7!uY09!uYA!#I#%op+01np+01m!#I#Jl!#I#0l!#I#8!&8x'Q<4!#Hf;!ui2!#Hf%!sa+O!#La@9Q;`fU!wO3<2!s:&!wA5!w72n!tL+!&8=$1S<8!w4%!vi/7?!vc7!t\5:Q;`fV!#MV2<2!s:&!t\&!&GG2!xw%9!tf0o!tf+!&7~$1!tc3pQ1Rf<!xN9!xF%23p+022p+021!xFJ20!xF020!xF82!%}f'!t~+20!sC2!x\:!sN3S<:!x_%20!x_6!v{1<Q;`fX!#NG2<2!s:&O!$;m-!v{'4!v{&;!v{/22!tS+!t@$S<<!v~5zQ7L!vx6!$9C+!sM$;p!t#03!t#+3!w|8!&Bx$@f!tC$=!t,3!w}&7p+026p+025!w}K4!w}14!w}94!w}54!sC2!w};!sN2!wz&!s2$S<>!w}2!&BD3!wJ%?!vI06!sx+6!sl%@!vL5;Q;6!vC4!t%/9!t%&A!t%07!t%+7!wL9?Q1RfD!wL%BO!&;=2p+02;p+02:p+029!wJK8!wJ18!wJ98!wJ58!sC2!wJ;!sN2!wJ&!s2$S<C!wJ2!vA+;!vA&D!vA09!sr+9!vA9IQ;C!v81g0239S<E!#Wp`b!u,&;O1!uP,;!t\+;!uD%Ff=f5!#Sc+F!#sx$<GQ1!%xh8!so'<!so+<!so%H!uR%!#T_%<I!sz,f!sz&JQ!s<,!sx,<F!#8Z$KQ<IQ3!#9/$KO2Q<JfKO6Q<G!$'W$1O6Q:tf0!%yF2<6O2O2S<LO2S<M!#V^-F!$ZP&!#cE%<NO2S<O!uO3_!u:'!u3-P!u3/!s^%QQ!s<-p+01E!s?&R!s?3[!s?&S!s?22=!s?$Q<Pp+027Q<Sp+01VQ<N!uS$<RfsQ<N!uS,<N!#Ye-<QfM!sE3!#W&%<T!sH%OfA!ss'1Rf!t<%S<Uf0!s^3!vR%O2S<V!#WLm!'uM$<W!#N82!#Hq%!#L73!$Pz%!#L7%<X!s/'Y!#N>5H!#xh5<Z!#NA;H!t%/!#NA$S<[!#X2h!%`k92Q!uE1\!',pcs!$|5+8uQ3rO2S<]!$|,,<^!%ACP6O4f8Q48!$|#$!$ym'!+%\F41!%v2/<_O!+%4/!%AO59G!+$W%<`!#ZT`!$sb$!us$a!%=@0<b!#Z_C!'}ha!%^3$!%;Z$J!%O2%5vQ<aO3S<c!'}A'!$w|e!$uK+<!'yVf<a!su+e!$x/k6S!$x/+<f!$yrd!%?{-!#_E;!wgDD!wg&5vQ9JO3S<g!tr+h!'zr4!'3Gq<i!'xrA6f1O2Q!'x['2Q1ff4Q1yf3f8!#?f&!$x9+5O2!$x6+9TQ1{Q4kQ1tf8Q1ff9f:O2S<jO2S<kO!$xD5!s+D!%?nUS<lf!%vl+2WO!%vl%<m!s8/!'3uA!sN+g!s0+_!s0&p+02Dp+02Fp+02Ip+02Kp,6Hxbeg0!'y#F!x-$!#cp~!#cp~!#cpJ<WQ<YQ<ZQ!#:c^!#:1e^!%TP,pO3S<n!%7:2<o!#:1M3zO4S<p!%T#/<q!%7=+!#9|25f!+>10<r!#:^,9I!#9}'48f8Q9H!%5YH!%5$C!%n`&2QO2S<s!%3Jo<sO3!#8N/!#:qM!%/<&!#5&rt!#5&?uf1!%lR$t!%]s$7O2f!%-p%9R!#4P$u!+-=,!sL$6f7O2S<vf8!#4eK!#4YWwf0Q!#4G0b!s0+!%,R>!#4Q6p+01Lp!#QV&F!#49E?!w=$!#hD~!#hD~!#hD&>Q;|fc!#`t26M!s:&!#`t46!$ny0yQ<H!#Mk,2!#OC$x!#e,96OQ5j!'4W26YQ!#ZP2S<y!#Ky$!zc$!#gW@?Q<2!';e46\!'9K/!',I9!u8%!#RC'=!#:]'=!#U^,!s2$S<z!uQ%{!uQ;]!#gX%|!#gX'}!uW,1RfA!#b04S<~!u]/!#Xp%@p+02?p+02>!#XpJ=!#Xp0=!#Xp8=O!#Xp3!uh2!#Xp/<z!#XH2!wD6AQ<2ff!wD6f!wDT?!tZ+?!wD-!,%6&1S=0!#YA%!vv-!#]\2S=!u%&!tx5BQ<2!'4621Q6\!'3a0!#gh,!'0#,!tx2!&ey'!$$x$!tx&@!tx'!tu3pQ!#^J2S=!ts%!x_%Dp+02Cp+02!&dUJ2!&dU$=3!xb,!&dU82A!xb5A!sC1S=!#mX;!sQ55!ub&!s5&6O1S=7!y;0!w;1DQ<2fi!#h$26\!s:&!#h$4!'-K,!w;2!%/6'2!%/6,2C!w;;z!#_M3S=8O!#h75!'+w,!t@2D!t@+D!t@-D!t@:70Q!'8g2S=!$`,'2!wk$Gp+02F!xSKE!~41E!xP9E!xP5E!sC2!xM;!sN2!uW&!sw+!xD-!#hG-77!vO;!%'6'2!%'6,!#[?&!vO5;Q1RfKf!y`$:!vX3!&+}$!sQ'=!tA;H!tA+H!tA-H!tA;?Q!'3m2S=<!wh&Lp+02Kp+02J!whKI!wh1I!wh9I!wh5I!sC2!wh;!sN2!uU&I!wh6!uW&E!vG;J!sp+J!sp-J!vG;IQ:!'/[1S==g024DS=>p+02Op+02Nf=p+02MfsQ2U!vA9L!#4X$?!vD,L!vD9L!vD5L!sC1S=@O2S=AO3S=B!vM8!sW4C!u^&!s5&DO1S=EO2S=Fg025ZS=G!#4\,!uH$Q2U!uI$!#4b/!#|x%@!s@,S=H!#5#'=Q6\fs!s=&Ip+01aQ!t#%!sK,!#fz$6[!sh/JQ=If~!sQ'J!sv+wQ:3!sv+KQ=Ifo!sK'!#6X+WQ;`!sK+LQ=IfS!sK'L!sK+NQ<2!sK&Q=IfJf9O6!s$'f5!${I^=O<S=MeQ!s&-S=Nfg!$t#J2O!$t#$=OfsQ1PQ=BO1O:S=PeQ!s&'!spE!sc+FO1O:e!#n'4=DO2O1Q!#lq/g026aS=Q!#pH%2P0!y\3M!y\+M!yM%R!y\&!%+n$1S=SO3!#mV+!#o+%1ZQ!s{0=EO3O1S=TO2Q:uf1!$VF':uQ=TO3S=UeQ!s&'!s@+!sl2g027iS=V!uY$S=W!tF%!u`%!&}-&=A!$h;$=?O1S=XO2S=Y!sD$!te%Rf>!#qG$=ZQ!$h|,=!&}s'!|>'!sZ,=Z!#rb7M!$gg$S=\!#38$!sp%!#pJ+N!t6&]Q!#sS8=R!s^-YS=^!sa,W!sa&_Q!s</w!s<&`!s<-!su-C!wS%aQ=^!wJ&=aO2Q=`f\O6Q=_fR!#sP&=]fAQ89Q<LO2S=b!#sb:|!#6P$S=cO6Q=X!$a['!v<$!#pFjV!yj%d!#pF2!&Mh92!&Mh/!s+%S=e!#pC5Y!#pC5=f!#pC;Y!s~2!sU$g!#pCha!uB:b!tB/S=h!$asOh!#au$\O!$as~!$asqS=i!~V,t!|d8LO1Q!}l%j!|,%S=keQ=ke!s]8=Y!sK%e!~X$BO1S=lQ!$s[$=?Q!#;b$m!tA;g!#3M%!%1\%!#3M'bQ=AO1S=o!#3=1!+2^$!'%90=p!~O/5rO2S=q!~O3!#=W&!#6H3r!~^,fB!#zU$!si%sf0!$S92!}E,t!uG+=sQ1ZQ=@!vF%ueQ=ue!sA1o!v<&b!v<&vg029?S=w!vA0x!sx21b!v9&y!v70i!v7&z!v72!$#P%h!$#P$={O!,Ye-!$xh%=|!vR,}!vR/={O2S=~!#5{6I0Q1i!#9`->0!#6,'>1!#6,-!sk$>2Q!s</w!s<&3!s</!#?_$!s?%4!s?3l!s?&5!s?22!tt%Q>!}$$EQ>5p+01gQ={O1O6Q>4!$%H$={!ww,={!$XT&>6O2O6Q>3f^!sH3!$$P%>7!sH%2fR!sy'=~fA!sT3!$$F'>8!$$r&!t}%9f0!sR4!yC'>:!xI+>9!vw5!#E<&3S>;eQ>;e!sR8=z!|t+i!y^%><g02:NS>=!y^/>>!t;<!yf%>?!|y2l!yh%>@!yh9k!yh%>A!}/5>B!y[/>AO2S>C!y[3l!yS'1S>D!yQ,E!yQ/!sa%FQ!s</w!s<&G!s</!yQ%!s?%H!s?3l!s?&I!s?22!tj%Q>Ep+02DQ>I!yQ%>A!yQ%H!yQ%>A!x,,>A!yQ+J!y/%Gf^!sH3!yQ'K!sH%FfR!sy+CfA!sT3!yQ,L!yQ'!t}%Mf0!sR4!yQ+N!x<,M!vm,L!$2K$S>OeQ>Oe!sH0>@!y=&l!y=&Pg02;\S>!#78/>R!t#4!y5&S!y30o!y3&T!y39n!y3&U!y36V!y30UO2S>W!y33o!y3-X!y3,Y!y30!sa$ZQ!s</w!s<&[!s</!y3&!s?$\!s?3l!s?&]!s?22!tj%Q>Yp+02CQ>]!y3&U!x8%\!y3&U!wg-U!y3+^!xi%[f^!sH3!y3'_!sH%ZfR!sy+WfA!sT3!y3,`!y3+!t}$af0!sR4!y3+b!x2,a!vm,!y3+ceQ>ce!sH0>T!y3&o!y3&dg02<lS>e!y30f!t#4!y3&g!y3,!xG&!xw&p!xw&hO2S>i!xU0!w+$PQ!sA%j!xS,k!xS0!sD$lQ!s</w!s<&m!s</!xS&!s?$n!s?3l!s?&o!s?22N!s?$Q>kp+02BQ>o!xS&h!wX%n!xS&h!w/-h!xS+p!x1%mf^!sH3!xS'q!sH%lfR!sy+ifA!sT3!xS,r!xS+!t}$sf0!sR4!xS+!#?P+>s!uD&O!s^&uO3S>veQ!s&/!wa5r!wa&wO2S>x!wa8!sA$y!wa,z!wa0!sD${Q!s</w!s<&|!s</!wa&!s?$}!s?3l!s?&~!s?22N!s?$Q>zp+02AQ>~!wa&w!vf%}!wa&w!v=-w!wa'?0!w?%|f^!sH3!wa&?1!sH%{fR!sy+xfA!sT3!wa+?2!wa+wO2S?3f0!sR4!wa'?4!wa+?3!wa,!s^$5O3S?6eQ!s&/5oQ1MQ!#FQ%{Q24Q6C!#pw%\S?7!$gpwXO1O2S?8!#OA2Y!#L}9!,J_5S?9!#OA5!,Je5S?:!#OA;!+gT$?;!#OD1?<!$h#V`!u3:!,GN/!&x5LQ1!$,DCn!&w{$?=!$,D2?>!$,DK6!$@O$!'8Y-!$@TJ6Q!'8M&!$,|'??!'7v'8[f6Q8\!$@=%?@!$,Ff!&gT'?A!$+?C!$k$9OQ8`O7S?B!sgZ8cQ4gO7S?C!$<vCM!$=bd!&8VD!&7y-!u$99;!vzA9:!&v?/!$=s&S?D!$=tk!&7h%S?E!'5N<nQ1{Q8hf7O2S?F!&7c%uf2!,}`%S?GQ!,7#2!}3$9UO2S?HQ1uQ9U!sS&!#3/-!s+D!$/yH!'5<&?If!$p80h!~U+o!s5&!$=`$?J!s8/!$=]B!sK$!sv'p!%Q8%2Wp+02Yp+02\!$07~!$07~!$076!x',=@!vZ%=@!xU+KeQ?Ke!sI-o!sI&o!sI&eQ=vQ!#W?$!sJ+y!sJ&y!sJ+!#:u%YQ1Mg02><S?LQ22f0Q=SQ1b!#q32!#Ic$?M!#q3+M!#q38!#Vn%O2Q=rO2S?NO3S?OO1S?PO!&~;$\!#<@/!tD$!#hN%?N!#hN$?!#[&$?QQ=Sf0!s]2!#h4/!sd%=\Q=SQ=r!sP+!#=%^=dQ=eQ=fQ!#cI^!#boB!$A%D<]Q3u!$Sn,!$R,a!$Qz$!#8n,R!$>/M!t?W!&m1$!$M9'!&z-'<aO3S?S!$QzK!#8sD!$PxD!$PC~!$PC+!$R-F!u|$9j!$P@$?T!wT+U!sdA?TQ4YQ9j!#9x1!$Pm{?V!$PmC0!$Pm-4Q1ff3Q1yf2!$Pm'4o!$Pa2!#D:%yQ!&It$S?W!#4C$?WQ9p!#:4S!#::N!$C50?Xf0Q!#9t0!$PV@_!sN+!#:%+g!#:%+!#}~$Wp+02Z!#:%%!$PV~!$PV~!$PV>!#6j%CQ=EQ=@O4eQ=XQ=iO6!s@'j!s@'S?YeQ!s&$!s?%Y!s?$o!sY$!#:8%=lQ=m!sa,nQ=WQ=yO4!#:6&!#c]%{Q!-<T&!#JO&Q?!%|1$!$@:&!#8e&!#^%%!y|+lQ?NO1S?Z!yz&Z!sh%f0O2S?[!se,p+02<!s^/!#9T%!#@A%!s5'!#Kw/L!tP'S?\eQ?\!#<{,>!#=F%>@!sX&>T!sQ%eQ>dQ>fO6Q>PQ!#`U$!sZ+S!sZ&S!sZ'!&$%%e!uR3!v'+}!u7,S?]p+02;!u:-!ts,S?^!#BX+L!#BX'_O2S?`eQ?`!u1/T!tU&T!t-&!u%,!sJ,g!sJ&g!sJ+!#=c%z!tq-tf0Q!-Bh$!tq'ap+02:!tq-!#ja+!s8$!s5'!s]&S?beQ?b!#@s-z!sP%=z!sI&eQ><Q!#jT$!tk+?!sJ%>?!sJ+!#@s,!sK$z!'hk'\S?c!#?86!sL$Q=\!yu+!#?2~!#?2~MQ<^!#RCK7!#RC$!'Jd'7!'JE/?d!#RSM!'KP,!'da07!$k~0!s@,!&t#M!#R&Tc!#?ID!$ipD!#?#q<h!#PP&e!#=Uo?S?f!x|<5yQ1{Q6:!,_w$!#P7-tf6Q1f!&`s$O!$Xvv?S?g!#<a3!#OWG!#<T&!&xa$!#<W,\!']}L!#:]$!#:o,!#<I~!#<IX!#<7&!#4'%jO2S?heQ?h!&y=&=YO2e!#;{'!s:&n!#586ff0Q?PO!&_r$!#;h/!#cH%tQ1fQ?Qf0!sJ7!#5a3fQ=\Q=r!sR1!#5i~!#5ig!{_0!,4V9!#5?&!#5-,S?if1Q3~O4S?j!$y4`!$e>&!'4>3!#3,+!sfE9j!#JP&J!&n#$?k!st2!#3ATS?l!v<0!yJ&f2!$d}&!'$$$f!'Hz%?m!$s;$!s2$n!&lg$!~bAS?of0Q1N!#ZL+!#G]:LO!tz%!}X~!}XxfQ=j!#Z7%NO2S?peQ?p!&j%&=Y!#Z/%N!#Z#-!}p/fQ=n!#Z/%NO2eOIi2g4Hfr!wy%gi2h2D!%e:$h!'HR$n201100001012!s/$00i2i1!,C9$ii2j3HK!sd%j!sX=!sS'k4Hms!sT%k!sT'1!sT<l2R!sR%l!t$712]!tZ$m1e!vF$mi2n4Hfr!+;#$ni2o3C!zI&o!thEp3HK!s`%p!sSEq4Hms!sT%q!u=Er2R!sR%r!u==!u8's4Hfr!#\8$si2t4Hms!s4%t!t6+0!t6;u2R!sR%u!t6Ev2B!,o/$vi2w3B1!}u%w!s+%!%N5%ap+01`p+01_!$U`;;L!%MJ7!&2g1S?q!#R#$!&3;+!s$$1O5S?reQ?rei2x4Hfr!#yE$!+1O$v!wOC!s+$w!wuEy3HM!t#%y!sSEz3HK!sS%z!sSE{4Hms!sT%{!xwE|2m!sR%|!wg?!sR%}2R!sR%}!x;E~2f!x;%~Q7n!&'Z+@!&'Zm!,aG$?s!&']2!+BC$?t!#vX4!+BF$S?u!#xh2v!&'u5M!#xh6w!#xh/!+Bw/!sF$x!$Htg!&G5$!u66!&E6%!u,'y!$HtN1\!#m>$PO!$Ht~!$Htr?zO6Q7gg02?HS?{Q7f!yV`?sQ?vQ?wQ!wp_!w>C!#ta;!#|T,!#z}D!#zPD!#z1D!#yj~!#yj~!#yj;!-:Z$!-:O$9!$$H$|!#g',S?}!#PV$~!#z$s@0!#z$>?FQ!#ye4!#yZ'2|O!#yZ~^S@1!#yZ0!&Hq$S@!#y]+1\!#^'&@3!s8/!#Q+A!sK%!sy'fPp+01Kp!&j5&P!%&k~!%&k~!%&k72O6!#?L%!+XH$p+01A!$n-BmQ7hO3S@4!#?Z-7oQ7x!#?:0eQ1_Q@4O1g02@\S@5!sd-O6Q1g!sC$!$V-%!s>,!t^J7j!#@|&gQ7jO!+eZ$j!#@f2e!+fs%7hO2g02AlS@6!s6%!#6R~!#6R~1!'hJ7pO3S@7!'h<G!$3_'!s<0}!+F#2!#S$-6!#`;-S@8!#`d0!#aC,??f6Q!+E#G!%GCDYQ!%:NK!$3o_!#{y?s!$1m1!t6D_!#90d!+A~PJ!tV<!w#E!#9?,S@9!#bo%@:!#9?t;!'Dz<uf0f4O2Q!$4=,6!/2w'!%J}+3O2S@<Q!,Wh+{!sD/7O2S@=!,W}$!#9p~!#9p$>f0Q@2Q!#9L0b!#9VN!#9L~!#9L~!#9LG!wb1!#Lt+!#IU%!#M'+!wo$e!sU27i!sN%7i!sG'O3O!-EM$V!s+$!#P~$Z!s+$Vi303HolpB0130!+rf$t!+vE%!+vS%O!+vL'\!+vL<\!+vL77`Q!,TG$O2S@?!+v7,@!'}h%=>!#:I+fIp+!+z#%AQ2UQ7eQ!$}f21B!$}f$1A!%3J0_!$}c$!s=3IQ6\!s=,fTf2O6fAf}!&ouKC!$zt$@!t'&1P!wO':S@AeQ!s&'!suE!sh,Q7eO1O:ef=!$[Y+I!&dt$@BQ!$yl27d!$xq$S@CeQ!s&'!s^%!sT6=V!t+$S@D!$yO-!t1$_!$vz$@E!$Qz-8>!$Qm'@F!$Q$/B!sU$Q@FfyQ@EfZ!$vx%S@GQ;!'&f$Q!+eZ/!&c-0!#Y2$!+zt&@HO3S@IeQ!s&'!sY9!u1&J!$e8-!u1&5rO2S@K!$T,/!&Cp&A!%l&/@L!u=25rO2Q@LfzQ@KfZ!&B9&!w:$!s|%Mf8Q5rQ!&C2%!vy&M!t-,!+zo$@NO3S@OeQ!s&'!sO1!u2&P!u04={O2S@Q!u03!$i:-!+hz&!u:,R!u:2={O2Q@RfxQ@QfZ!$k%&!u:$!t-%Sf8Q={Q!$kp%!ti&S!t85!wX+TO3S@UeQ!s&'!sY9!uL&V!wX6>!{}$!$bq3l!wX6X!uD2>AO2Q@XfwQ@WfZ!$ft&!uD$!s|%Yf8Q>AQ!$gc%!ti&Y!t-,!wX&ZO3S@[eQ!s&'!sO1!u2&\!u05UO2S@!%$b3o!u06^!u03UO2Q@^fvQ@]fZ!$bq&!u0%!s|$_f8Q>UQ!$c`%!t_&_!t-,!u0&`O3S@aeQ!s&'!sO1!u0&b!u05hO2S@c!u00!th$D!sA$!u-,d!u-3!s_$eQ@dfuQ@cfZ!$_O&!u1%!sD$ff8Q>hQ!$`>%!t`&f!si&C!sK&gO3S@heQ!s&/!to/wO2S@i!to8w!to/j!to3!s_$kQ@jftQ@ifZ!$\]&!to%!sD$lf8Q>wQ!$]L%!to&l!to,!sK$mO3S@neQ!s&/!$[`u!#aI%@o!#a|2M!#_i,!+{l/000S@p!#ag5O!#ag5@q!#ag0S!#ag1@r!$[?U1T!#aU9U!#aU/@s!$[BFQ6BQ!,k=%p!#a[+M!#a[~!#a[p!$5[,!#84'!v;%!s5'!$OP&@teQ!s&'!s[+@P!sT%@P!$O0'!#Rk~!#Rkg!#JS/!#}e2!#}@D9P!#`>C9!#`>E9PO7S@u!#M3V!#Ld0!+0i&!&Rd$@v!#|j'2`!xK-y!-2P%@w!#}+'@wf4O2f5!xL%x!#L7Ff0Q22!#Kg-!#]|'!$S~&fLfi!#H2%!$Dt~!$Dtp!#C,'Q7d!{n-4S@yeQ!s&/!sU%@JQ@DQ@PO4efoQ!$C30!|O-!s5'!#3k/!%X[&2S@zeQ!s&'!|^,\!|^&\!s\&@!&-y%efnQ!$B10!t8-!s5'!$A<%S@{eQ!s&'!t%,b!t%&b!$Ac&fm!$A91!sy't!s5,!$A9&@|eQ!s&'!sy,V!sT%@V!$@q'!~\~!~\j9WQ!+1W,!{+$zp+01IO!+1W~!+1W|!wz$S@}eS@~Q@}e!s&$!sG%@J!#77~!#77u!$5s9}!$5^&A0!#7DCk!#6z'9k!#6YNSA1!#6S1!#6P%A2!-Aj%Q?mf3!$3v<SA3!$3p,!yo%!yy'!wn%!&b,~!&b,p!#9K%!#5m'!#>Z/NO2SA4eQ!s&'!#9D%J!#>K%!$3L$!so$!#Y\5p!#YU'n200212Y!$%9$21100!$%G$fIf?O2i312b0pB213!$%A$YQ2Nfzfyfx!#l45!,Z~$7WQ5!,Sb0w!,Sb5!'uV&2SA5!,Sb+w!sC2O2SA6!#m-+A6O1Q1_!s-$!$gx%A5!,Sb8e!twE!,\w$A5O1SA7Q1b!s1&8O!,\V0!tn+A8QA7!tf,9!tf-9!tf&9!tfEi324Hfr2!wJ$2i333A25!s3$3!$/?C342A1!sR$4!sRE53HK!t4%5!$1hGZ!$08C362R!sx%6!$/dC373Hk!yJ$37!z?-!z9%7!se+!$645!zq%012U!sX%i383Hw!tR$38f0O1g02C<Q4|O1Q!%u?%9!-bI<G!-bI+7U!-e44!,^S%!s>51t!s2&!-g<,Q5S!,_C$!sU/!-`=%0!sp6]!sp-]!sp1!,_C1!-u>&_O1Q!-u#6_!sd0SA:Q!-]m+!-u#3!+lw$A;QA:O!-u#A_O1!sL$SA<O2Q!-tn$A<!-^i5O!-_8&A;Q!-_8:!{L$SA=!t<&!-`?/!v4-!tm&!-`p&O!-`?/A>Q!-`?=SA?!t>1!,av6bQ2Ufa!%bZ$A@!s=+!-sR%f2Q5BQ!-r%2!sV&!-e6$dfc!sk$!#3<7!-qp0Q!-oG$a!#57%!wF%a!uW%!%t4$AB!-oJ+ABO!-oJ3ACO1SADQ1bQ!s1%EO!-oJEAC!#4B&EQAD!#4B&!tT$!-oJ$A!&Ko$!#7//TQAF!y\0G!-oJ+A!%p+$!s-$!#59+H!#59,H!#59%H!sG'QA!vc/101QAC!wd3!,l_0!vE'!x|/a!v$,IO1SAJ!t\$!s1$K!#7/2I!uk'KQAJ!tt,L!tt-L!tt&!%kv+AI!tc1!u&1!#7=&pB112U!s+$!,eY%!ts/^O!}j,A=!z3/!yw05B!y^-!-o>&a!~1&SAM!~43a!~42NQ1b!v/%!~4,AAQAN!}}CaO1!sL$SAO!}},O!}}@A!t:-!}}4SAP!-p40AM!-kj-AP!-p49b!#4m'!-l?6y!sI'!uj/QQ!-iz$!#4x7!s>$SARQAQ!uyCbO1!sL$SAS!uy,S!uy@R!tI-!uy4!-p|'ffefd!#?&A!~d%c!~d0!'<''SAT!~a-T!~a6UO1SAV!{_$!s1$W!~aH!-|'&AWQAV!~a7!,MF$!~a3X!wE0Y!~a-Y!~a&YO!~a-Z!|k-Z!|k&!-{N'QAX!~a3U!#A,8f!-r^0d!y?Ee!y?2[Q1bfe!y?:!s>$SA\QA[!y?CeO1!sL$SA]!y?,]!y?@\!tI-!y?;!-sK+g!uR$!-sE,!s7%O2g02CU!#y2$!&d5YQ1Ofk!'ms$iQ1P!/EM$[!s,%bfhO1fH!'=2^jfH!'=2%gQ!'=2$E!'=24ffg02D`fkO!%`k,jQ!-rF8i!#o%-feQ1RfH!-r>$C!';I3j!#uY$A^!sm3b!sm2c!sm&r!sm%!-r3m!-&p$A_!-g[/!#C7%!#hx/!-$6%!#jp0A`!#jp1fu!#jm5Aa!%G@7!-#W$!#jy1Ab!#UFG!#Te8!'8qD!'8DCg02F5!$6#8{O6SAc!#e[B6A!$4GCfQ;r!%-;&!#V#F!ud&;!'F{$M!+p/$3SAdg02FYSAe!v`%Q;vQ1!,O:&3!x/$f3f4O2SAf!$2l9!#VI'!}~%{!#4/,fLfRp,7Hwnext0!$c&/!#m9~!#m92!zB$2:!zM%!/DW$!-D<$!#\OaA_QA`QAaQ!z/J!$Tk?!-%P$!|?3!$0D$Ag!wB'!#\{Z!#\kD<!+[Q+<h!#\kN!#\h-f0Q?mO2!+w$%f!#k~%Ah!#\h<f0!#9`+!'-N1EO1fL!#\g~!#\gu!#9L$2AO!-wCv!-$=$Ai!#6f/u!yM7v!#5l-SAj!s/'k!#6i2w!#6i6l!#6i/6!0#Z2Am!#zXRf|!ts7}!ts1n!#zRH9Q!-ol+!y<&!/\L&!s5+g!s0+_!s0+!&b~D!z/$qfsfvfw!-ox~!-ox~!-ox~QAiQAkQAlQ!xpM!xDK!$#p/EO1fu!$bJ~!$bJqL!&W0=!-jP&5A!-l2,A!-l2+!-U^1!#US$<!#IF+i!0?g&Ao!#CY&!/NB<11Q2RO1!s$/SA!0Xr';QAp!'CV+AqQ!-k93!-VU-!&Z~9!'iR$!0A+$!t[$O2O!#RR+!#Ei$0Q1YO2Q1ZQAo!sC+uQ!u80!s~%!+HG$!u_$j!u_+rO1SAsO!&E?%Q!+_@@YQ9|O3!&\,5!&J\2!tx$!s$$pB!&\-CJQ5Bfk!wa<ArQ!-X?&!wR&A!%qu%At!-A[4k!vt;^!vt8j!vt<5pO2SAuQAs!vr,!tX/!s|%`!vr,k!vr&!#I|$!vl=!+]j&5pQ:8O3O3SAv!vo&SAw!vr,6{O3SAx!vu?Q2Nfmflfk!#URGj!#UR/!$\e'SAy!#UR,y!#UR5zO1SA{Q1bQ!s1%|!#URGz!#UR&|QA{!#UR6!#Bb$!#UR2}!#SX/~!#UR,~!#UR%~O!#UR+B!-AH+QB!-AI$!s-$!#UR&}!#UR2z!#UR<!zY6LQ5Bfm!#3<Al!|['B1Q1b!/Al%!zZ7m!zZQl!zZ7AuQ1ZQB1!~I-!tE/!zU5m!tl+2O1SB3!z[/!z,/:0O3SB4!z,9!v85MQ5Bfn!v81!-jw,B2Q1b!/D]%!v%7n!v%/!&a%8!v%/mO!}]91!}]%B5QB3!v-,!tJ-!s|&o!v-,n!}]8AwQ!+g@/!-mi+2Nfqfpfo!|qHn!|q0n!|Q+B6!|q,B6!|q5B7O1SB8Q1bQ!s1%9!|qGB7!s|&B9QB8!|q6B:O!|q6B:!|q/B;!|q,B!'?T$!s-$!|q,<!|q-<!|q&<!sG'QB:!|q2B7!|q<!yY1OQ5Bfp!yY13!|k3o!wu&Q!-`9'!ye7p!ye/!&cS8!ye/p!ye:4!#[i%!yB'p!|J+=!|~/=Q1b!sj%!t5'x!sZ,q!sZ+>O1SB?!|~9zQ:J!#;y8Q!&dL<!u9/q!u97;iQB?!tv,>Q1b!sO%!sr'~!tv,r!{n;!sQ%!'NM$Sf!y9$@!ty7Q2Nfuft!&\h$!|$Dr!|$0r!{`,A!|$-A!|$6BO1SBC!z\$!s1$D!|$H!#u$&BDQBC!|$7!&eF$!|$3E!|$0F!|$-!'k}$!s-$!|$,G!|$-G!|$&!#tK'QBE!|$3B!|$<!&f]9!x`/t!zs:8!zs2t!z?+H!zs/HQ1b!sj%!t5'!'YL'!-aG$!sZ%IO1SBJ!y%9;Q1RfV!y%%K!y%8!u:,=!u:8u!u::9!#7n%LQBJ!u%,IQ!-c'1!-k\%!u%$v!z~B?Q1RfW!t{%M!t{5Q2Nfyfxfw!z|Hv!z|0!-Vf'SBN!z|-N!z|6OO1SBP!yX$!s1$Q!z|HO!z|'QQBP!z|7R!z|8R!z|0S!z|-!+Vu$!s-$!z|,T!z|-T!z|&T!z|,R!z|3O!#pE>!&iq0!xb/w!xb:<!zv2x!zB+U!zv/UQ!-f^'!t5&G!sZ,y!sZ+VO1SBW!xy9IQ1RfZ!xy%X!xy6!td/=!zH&YQBW!tS,VQ!-gr&!sz'K!tS,z!zHBLQ1Rf[!tM%Z!tM3Q2Nf}f|f{!zFHz!zF0z!y~,[!zF-[!zF6\O1SB]!xz$!s1$^!zFH!/q#&B^QB]!zF7_!zF8_!zF0`!zF-`!zF&`!zF/a!zF-a!zF&!$&Q'QB_!zF3\!zFB1Rf?!yr2{!wi-!xB&!s?%|!#?E,|!xN-!+[U$_!sj/}!z&+b!xX;SQ1Rf^!xX%c!xX4!yb&bQ!-k#$!t:/B!t:2~!yiA!+\C$_!t7%!/:%1!%,b%!%,]$p+01@!ypH~!yp0!#My'SBe!yp-e!yp6fO1SBg!xL$!s1$h!ypHf!yp'hQBg!yp7i!yp8i!yp0j!yp-j!yp&!%/t,SBk!yp-k!yp&k!yp,i!yp3f!yp=!yG&!$E~&!yJ&!$F',!x9'D!x91p!,U}%!x<>!+]d$b!x<%!'$O1Q5!%]6$!sq'!$6\0SBmQ!-fK'!,3p@!wY'!#a-'C!sg%n!ws:!w<-!'tv$C!y7/p!,47-f0O2SBo!wS+!sC&f0!wO,pO1SBq!x?55HQBp!xe/r!uT-!y9'q!z22O2SBs!xH-s!xH&!sG+QBr!x71QBo!xH9pB012\Q!ve%7U!v;1!$@|$!s:21t!uX1QBnO3Q2>f!$L&&!'-$$!$Ab&f2!#e=+!sd/EO1!$OS$!$AZ6f!w-0G!v8%tf!06yB!sS&f4O2SBuO!$+g&Bu!$+g7SBv!t;&Bt!sc,!t1&SBw!v`2!$?k5gQ5Bp+01!+K[$SBx!s@+K!#O+$f!#Nk7!sY,!-zi'Lp!%,0&J!$?zF!zgAI!zg3!0}6$By!zj$6O2SBz!zj0I!-L9%B{!yt'|O1SB}!zm9|!zm/~!zm6}!zm5C!#]<,C!#]<%C!#]<+B~!zm3!#]<9!~r$!-|3-f3!u:&!'f2%!yd$Bv!wt/!w]0At!wD16!xq'yf6!xi'C1!yw6B{!yf,{!$F46C2!$<<0C1!$5N-C2!$<<7!{O1!%U?$C3f7!{O+!$685!{Z5J!%5c%C4!tr+C4!tr6!$;5&p!,1jC!z$JK!z$3!,1Y%SC5O2f8O2SC6!z$0KO1f!#ZF'SC7O1SC8!y}8C7!y}-C9!y}5C8!y}6:!y}-:!y}&:!y}+C9!#Ao>!wY8LO1!,w?$!wVOM!,Wk%C;!wV,;!wV=!/'P/!tH+O!tH$<O2SC<!%44,!s3$O!/'E+!&BN-!wb0P!wb3P!u~'f=O2SC=!w_0PO1!s=%>O1SC?O2SC@O1SCAO1QC@O!'8%$SCB!y,$!yR$Tp+01Sp+01R!yWJ!-R+$!xZ5f0!xY/C!xY5!sa%!x]6!/=/,C!/=/%C!/=/+CC!#;:=!',R'bQ!u`%E!#?/+!uQRf0O2SCF!{'6!we-f>!'<U%!wf'Q!wf3!-S2$CGO1SCHO2f>O2SCI!wl0QO1!s=%!';;$!'<_&!v[,K!v[4!$-p,!}P%L!vY%M!vY-M!vY&!&HQ+CK!#>m?!vY%C>!vQQ!vAKCIf0!uT8N!uT/!u?'O!u?-O!u?&!,5C'QCN!u?AOQC=QC>O!/&g$5WLEG1Q:i!u?$f0!tc'CGfTfLp+01OQ3QQ7|Q!wh$H!v#%f!u~$!#F~'U!/&V6f@f:!//[%!sy$O1SCPQ7~f>Q!,us%y!xu,!u]-SCQ!#H&%Mf>QCQO3SCReSCSQCR!%h/k!%Y;$C!+u83!$]q%!%'E3!%mn$C!+u82C!+u86_!$1i5C!+u8<!+p^%!#Ix,3SCX!%h;hg!uE:h!tB/SCY!&64Y!%TO+q!-sHT!-Xx3!&6E-CZ!-Zd98yf7Q?dO4!,wt;7Q8z!-[=-!s=,w!'h;e!'yf%!&Na$S!'hD%8aO2SC[O3SC!-UQ'C!0vb`C[!-s>/SC^!suC!-p5E!%TAp6AO!&Mmt?SC_!&Mg<!-W:&yf5f2O2O3SC`!$G$$6!&Mz$!%S;$8hQ8h!}_/!s+>!&7CPCa!$:y-nO!$:y/!+F{/!$:l5!#>W'!-VX'[fLf~p+01]!&7J~!&7J~!&7J6i397heq_opppB2139O2!$Ro-p!%LS$CbQ1!'EH7!$>\$!,Bw$!%Cn+Cc!%?u/S!%Li$Ccp+01KQCbfkQ!/3b+T!t1&df?!'D^2Av!#<3$e!%@0,Cd!tN5!/Ry&!/3_-TQ!1ld%!%M#-5OQCIQCJ!#?R$f!s['!#:N$8AQ!/3`-c!1fq&!%U^+!/1~$?O2SCg!-4?$!/3M0Q!/3H58H!sq&QCgQ!/378!vT$]Q7lQ8JQ8Kf?f?!#<e$f?O2O<SChO<Q8M!tJ+i!-x{/?!#<p&QCgf?!,{4,?!#@0$!sB'Q!/20'Cj!u@&@O2SCkQ!/2$m!#<j%l!#=B2_!#:{9`!#<?1000SCm!#=?5a!#=?6n!#=?;!$of$Co!#=B2p!#=Bhi!uE:j!#=B0q!%jkY!#=H2!-T=1mQ3nO3SCr!-7%'!-7E3!0@~165O3SCs!-Tu$Ct!-7a3!#>CG!1;3'{f8Q42O!1;W/!%0n&8Q45!+:v'!#>6;8Q40O4SCu!1<@59HO4SCvO!-Ttt!&cOB!-oa'2Q4!$le$Cw!#=j'x!#?RF!sV-y!-6lYCw!-6l/SCzQ4Q!-6ocCw!tm$\!%n{I!#@PD!-qh,!//T&!&f,r!s+$^!-Q-F!#5`%7!#KR'0f7!#5_,7Q1|!#[7$!sG+8Q1yf6f3O2SC{O3Q1uf4!#];$|Q9S!%~z%6:Q@=!#@%I!#@/T!-Pg/!#@8,!+[n$}O2SC}Q8lf]!s=/[!s0+!#@@ELfMfNp!#sn&_!&f4Q!-1%~!-1%qpB2139!#=]+1u!#R%%?!#R%$~!//g'Cg!//gB8oQC~!#=B%!//:Kp!#=z,ChO<SD0!/-~%8rO<QCiQCjQ!#<Xd!%Y3:!'3H$!#<a1!'[i91!'[i0D!,Yu%!#<a5c!,@wMc!#Rw4!%YHVh!u&:i!t,/Q!/-pg!/-<P!#QO+xO!/-#9CZ!s>$!/,RW46!/,R~!/,R5CyO7Q!/+^cCw!-I=/SD2!%GZ+!/%pu!s+$c!s+$d!xOF!/%]%!#8`&!-CO$!/%O&7f5!#8n$6:!/%O+6;!/%O~12df!'2a0!#h@$C}Q1tf]!#i:$D3!#:k%]O2SD4!#8L0b!#8L<!#8C/Y!#8>$+01a!-b1~!-b1~!-b1Dp!#8C-!#6T^CTQCVQCWQ!#`X^!#_~B!zV,!$sTT!',gCD!'%z+SD5!}:+?U!$t%[2QA2!#RZ%|Q1y!%Qh%!$t$?!#YD+!#?p'!%`Z'u!$t$~!$t$pp!#?22t!#uQ2RO1O2SD6QC~O2SD7!#uH$!sN%D6QCgO2SD8!s<%!-c:?D7QD8!-c:bD6QD6!#kl%D6O2!#@L%D0!/$D'9D!#?imClQCmQCnQ!#SQ^!#RwH!'0z?!s%$!#RV:CsQ<nO3SD9!#S$=p!#RdQ!#=U/:Q41O4SD:!/$Z'!s@,!s6&yQ1Mf:O2SD;f:!#jM,D<O4SD=!-cu;!sg'9^!s]1>O4!s71?!#Se;5!s6'z!sX1@!+gA5!t='4!t+0!#?]v!/B/B9K!#SI/!#SF<9f!soG!#SI+DA!#SFi?k!#SFI!sr@!'QJ$!+V`L!#Vu?UQ!';N$CwO!/'W-4O2SDB!t0K!#DU9!-d0;>O6SDC!'@3E!-c6~!-c6+C[!xX+D!su,!vUH9K!vU%!vJ+SDE!#p8-!#W|sei3:5__x1!%[S$!sS%!#F^0!#5SI!#F^$:!#F^%3f9!#X@%f;!s9'Q1|O3SDF!#XF,:Q?nO3QAf!#:v+1f!%9K$f5!$1G$!#Y=$!%qP%f<O2SDGf@O2QDG!s%&!sa%?Wf;!sX%!#XqO!#XwZepB1!vN$!#H$2f0QC}QD3Q!#GT2!%,x<!/&k+2!$10-!#@>+!#Y-&!&FR$!#Y0F!#?N$!#Gk~!#Gk~!#Gk~!#Gkn!%vq0nO!%vq&[O!%vq~!%vqop!w8%1!%vw,QO!/%P,CfO2e!#EU3!#ve&!#EJ%H!/%H$!sC4gO2SDI!/%eEDHQDI!/%ehRO1!s0-!/%e-!$cL$!#Ef,!/%e$9[!#Ef~!#Ef~!#7<B!#E<4!/c~+9\!#E5?9]f9Q9_!/%;C41!/#>/DJ!/$E2!/Fc;!/$=44!/$=-SDK!so1O!/$=~!/$==!#pR+DL!#D2=1!srG!#D2,M!#D2F!#]W,!#@a:!'YLC!-~TE!#ruU!1+W$!/%h+!#B]/!-|>v!s+$!-|65!s+$d!{xK!-|<28!#@3&:QAd!#?~$uf9!#?Y$t!%Kk$8!-|5+9T!-|'$!#?s$pf:O2f@O2Q!-{T~!-{T-!s+$d!#qR%!#_c+x!#`C$!#?Y5!#`/E!-{a,20O1!#`<&T!#`AO!#?T~!#?T~!#?T$!#:U-QO1QC!&'u'!sA&Cf!s:-!-{~HVQAq!vf$!%3y21!-{~9!s%+5<O1O1SDNO1SDO!%C5/DP!%C5+DP!%C5+DQ!-|;]V!&]X$DRf!-h-/f@!1Yf$SDS!-NG0!-{~3D!$x4&!$vn,!-{t6!#]G'!sV%!-C/%f@!uS$!sf%4uQ!-zl-!0`11!-d7'!%?6%!-zWQW!$\}%U!wY9!v{$O3SDT!-zW&DU!vnQ:z!va2AO1f3O3SDV!-tQA!sG$!va2!-tQ6!va+T!va0A!va1!-tL-:e!vaI!$Pg%!-VB@!$Ve5!$S2&SO1f@O2SDW!$\N75TQDS!$Pp2DX!$V{4DW!$Vw4DY!$Q'+DYO1Q1_!s-$!$Q'%DX!$\V<!x~?Y!x~&W!x~%!x\S!|L%Y!-vc5fCO1f5O3SDZ!xfCZ!xfRV!xf0C!xf=!$~81!xf6!v8>Z!v8&!,`012Q!|&+!u#&!-z-OZ!vI7DO1f6O3SD[!vI2!-yq2D[!vI5!-yg6!vI+W!vI0D!vI::IQ:o!vIA!|%&!-X=@!|%>WO1fDO2SD\!|%<[!|%4]!|%6\!|%6^!|%-^!|%&!-P}+D]!|%=!xf6\!xf&Z!xf14!xf3!-z_P\!xf7FO1f8O3SD_!xf2!-zG2D_!|16v!xf>!-Z</fF!|1;zQ!%%i1!xf-!v85]!v8&[!v815QDT!-z<]]!-z<5fGO1f9O3SD`!v82!-z#2D`!v86}!v8>!-[u/fG!v8:70Q!%'j1!-yw2!-[`@!{p>[O1fHO2SDa!{p;!u|+H!-zN/!{~,b!{~6a!{~6c!{~-c!{~&!-Bn+Db!{~<!xf1_!xf&]!xf17QDT!-{%/!-zBP`!xf%!-z?/fJO1f<O3SDd!xf2!-z&2Dd!xf5!-z&6!xf+]!xf0J!xf;;Q!%+<1X!{v/!-y8Pa!-y85fKO1f=O3SDe!uX2!-x{2!sG$!uX3=!uX>^!uX0K!uX;?Q1Rfc!,;]3X!{D0!zh$!'U#$!{DQ_O1fLO2SDf!{DDL!-yG/!{D,g!{D6f!{D6!1GV,D!1GV%D!1GV+Dg!{D<!-y;Pd!x4%!-y8/fNO1f@O3SDi!x42!-x{2!sG$!x42!-xq6!x4+a!x40N!x4;IQ1Rff!x4<!uVNe!-xc5fOO1fAO3SDj!uV2!+p%2Dj!uV6u!uV>b!uV0O!uV;LQ1Rfg!uV9!zb&!-Qi@!zb>cO1fPO2SDk!zbDPO1!-xe,!zb,l!zb6k!zb6m!zb-m!zb&m!zb,l!#@$<!x+Jg!x+%!-y=/fQO1!-y24!-y$;fRO1!-xu8!-xk6!x7+e!x70R!x7;SQ1Rfj!x7:!t8+!-xV;fSO1!-xK8!-xA6!tk+f!tk0S!tk:!%Bq$k!tk7!yz&!-Tj@!yz>gO1fTO2SDn!yzDTO1!-xY,!yz,o!yz6n!yz6p!yz-p!yz&!1?$'QDo!%,W>1<Q!-y&;fUO1!-xw8;!#9}>i!wA0V!#EQ:dQ1Rfn!wA8!t6,A!t6>j!t60W!xQ;CQ1Rfo!t65!xO&!-85$p+01l!xOQkO1fXO2SDq!xODXO1!-x[,!xO,!%An5D!%An5D!%An,Ds!xO&!sG+QDr!xOCF!vd>l!vd0Y!vd;GQ1Rfr!vd6!-xe3f[!%,K1n!%,K2!%k$'f[O!-]Q,nO1f[O2SDtO2SDuO3SDvO1Q!-x-,D!11:&!t3$!vb%w!'TE&!tG%Du!-x-,!';A0Dw!uO&!-oZ,f\O!-oR/!-wj820!-wj6f\Q7~f\!%&&2oO!%&&/D!3W?'f\QDxO3SDyeQDy!$kcj2:!t5%z!+dl2;!y3$!$S|3!,[v&!x3+000SD{!+dl5=!$kc5D|!+dl;!,ZN$D}!$kc1D~!$kcg!,MA&!uE4F!uE/SE!&=UBC_QCaf0Q?_!sf&!,F:/!$_gGy!%0d$!+?o$!$y+~!$y+~!$y+6p!$xy+!{t%!-y@9oO1f\!{t'g02G6p,!-5Y^Gf]!#q[+fKf?!$y^%;fQ!$z>/f^!}5+!&N&%K!%a-$E1f2Q5pQ;hO2SE!${1+;l!sg1!t4&1O1!so,SE3!$zu/P!&OS$E4Q!s?122!'Fb$E3p+01kQE4p!%D{$!-b}'^!,6H2!${/%E5!vq%!t}$!t&$6f2Q5rQ;oO2SE7O6!#3I1!$4m/O2SE8!#3I']QE8O3SE9eSE:QE9!#3Lk!#34$!#3I1<!}&-!~70!$b972>!-YuM>!#441!-cc_<X!%5UY!$+L4Cs!$Jb6!$+Q7!,vB,43!$ur4<r!,vQ+0!,v$,SE;!%4nlFQ4cO3SE<!$DCI!-d}E!tJ@cQ4Y!0$k,E=!$E\]QO7SE>!$ED~!$ED&!'u8,!-g&$!$&wy!3#r@!$c8$Q!$tH&!%\9%uf5f8O2SE?Q!$&:$;O2SE@Q9RQ9R!'tZ%6:Q1t!+F1Q!|e'!$tiSf!$tc,MO!$tc%EA!s8/[!s0+!#;uD!#6r%MO1fzfLfvp!#di%2<!&Iw~!&Iw~!&Iw6p!$%z$!#7:d!$rk9!,up%2iQ;x!#6~;@!#6~A!-r8+!#6o&!#6cHE!$qSGQ;yQ!-fw3!'Ng%!s2'!#8H$!$C\~!$C\u!,}_?LQDQf!/sx1!&>j,!3bx&p!#?]$f^O2SEBO2!/2w91Q!$-j1EC!$-j+EC!$-j+ED!sh7!$/o'1Q!28$$!sr1E!sr-E!sr+!#PK/1!uB&!#UC$!&@=-!-hF$EB!#U_'uQ2:Q!uB%!sG$!0+B$!&K\$p,2W!sP$!zj&!-h]7YQ<0!&Jt+!&?k8!{+$!&Jg@MQDT!/6w4!wH82O1f_O2SEF!wH+!w#$O3SE!2<m&E!2uj%EH!%^60!/7++1!-dn6EF!v72F!v7+B5!v0/SEI!v3>5pQ<6O3SEJ!v6&SEK!sm&6YQ:<O3SEL!vG=!#Wz$25p+024p+023!#WzG!t{$!#Wi@_!#U'022!#U'1!-ao$O1O2f_O2!sx$!#X?4EM!#X?4EF!#X?4EN!#X?+EN!#X?$EN!sG'QEM!$-i>!y74OQDTfK!y7H4O1faO2SEOO2QEGQ!xs4K!xsAO!xs2!sm$!x^-!x;/7@O3SEP!x;7!u:5PQDT!/:#21!u:95O1fbO2SEQ!u::L!u:/!&HT,!-k7$EQ!u:2Q!~@/2!&'%&!~@6!uS,pQ:JO3SER!uS5!z`&9p+028p+027!#_\O26O1fcO2SES!zqDc!zq26!zq3!'BJ'fcO2QES!zq8T!zq6S!zq6U!zq-U!zq&U!zq,T!#|YIRQDT!3;v%!s:+3!xW97O1f!$H<$!xT7N!$-$4!xT%!-lh08O1feO2SEV!xe2V!xe+;i!x^Cz!/|a$EW!x^61!-m6?9O1ffO2SEX!tM2X!z4/6!z4G70QBKO3SEY!tT3!z2&=p+02<p+02;!z2Q:O1fgO2SEZ!z2Dg!z22:!z23!%r7'fgO2QEZ!z28[!z26Z!z26\!z2-\!z2&\!z2,[!z2<!&EO-!-nE1<O1fiO2SE]!wX2]!#:o+L!wQC;Q:eO3SE^!wQ4!tE,!-na0=O1fjO2SE_!tE2_!xw/:!xwH?QBXO3SE`!tL1!xu&Ap!-=C'!xuQ>O1fkO2SE!$1-Dk!xu2>!xu3>!xu+kO2QEa!xu8!$1\5E!$1\5E!$1\,E!$1\%E!$1\+Eb!#m5A!-op1?O1fl!sI$!wM-!sD+@O1fm!x8%!xz%Y!wTCIQ:vO3SEd!wT2!t&5AO1fn!t&-!,os$!x_FL!$9|2!-td&!,d;$p+02C!xZQB!2]:$SEe!xZDo!xZ2B!xZ3!/m[&2foO2QEe!xZ8f!xZ6e!xZ6g!xZ-g!xZ&!/O,+E!&:j?!w2/CO1fp!w21@!w2HSQ;7!w22!'Q5/!t/'EO1frO2SEhO!'QB3!s:$1tQEh!ul/!#Eh/h!vD$!wb8FO1fs!#7~$!'QR4!sK'GO1ftO2SEi!t9&!&?'-Q!&7#0!&$|$!sa+IO1fv!&%s%SEj!#<F0!&5i6eQDT!'NV&Ek!s=+!21N+!#=66!'NV,p+0!s'%Mp+02!&-Y;!21Q2!zH4x!zH2!&-h22!09C'fxO!-7V,KO1fxO2SEl!zY8m!zY6l!zY6n!zY-n!zY&!#x9'QEm!zY9!yZ$t!s+$!'Kf3!to'H!&zL$SEo!x&+57!wP/!w<0EG!v{-!&,~%!sz+!&,k+!s9-O!&,qA!w+0z!w+2M!w+3!&#x'fz!w+/MO1fzO2SEpO2SEqO3SEr!w24s!w26p!s:-SEtO1SE!v'$vO1SEwO1QEv!w|&SExQ!&-j&2Qp+02Pp+02OQ2UQ7k!&+s2f!wp$v!#|A&!t4,1SEyO1SE!t|${Q!&%f&!sx3!zb2!vE/Ey!vZ9{!vZ2N!vZ3!#OK'f{!vZ/NO1f{O2SE!u[$}O3SE~!vZ2!vC/F0!vZ'|!s=0!#~q$F2O3SF!vP&F4!zt%f0Q1_QF3!{7,!z]'!+~o-_!vN$SF5!v3N!t0'!w7&F2O1QEz!22^AEt!w=]F0!&,a/!tJ-E~O1SF6!tM$!uC$!s6$7!tV>!}B,!t\]QF1!t]6F!,G<$!tL;!yT'Er!xQ8QEtO!&-},2!-@+%!0Ai%ef0fJfBfY!&-w%!|o,F8!22$%!{j0}!$,,'{!{e$F9O2SF:!#k|&<Q;S!-<r,!%u^+i!%tS$F;Q!%u^9!$+n&O!t/+|!t/%<O2SF=O2SF>O!#z%+F!#{@&!sj7!{j&O2SF@O1SFAQF?g02HA!tu$!sZ%ZQF@!s`8QF!15~$!#y_%!%R'%Q1Z!s:,y!}9,!|C0!#`p&Mf{QFBO3SFCeSFDQFCQ8A!s@%!ug8f|!t{%EQF>O!'+d$MQFE!v;9!%t$$!}G$FO2SFGO2SFHO3!%$~,Q!#r6$!%$>-!s9+Q!1Iu$!tu%1f0O3!1I~0QFEQFE!u`&FEO2QF>QFH!%%aa!$$U&P0!t$%!s1$O2QF=QFG!%&eg!v:$!s0,!%&e,2!0Ff$F<QFF!%bsT|O1!s^&!%yoE|f|!%yo%|O2O<O<OBSFIOB!%yu'!w}$J!%k;/|!yK'QFFf|!%k<,|!~e%!sB'Q!%yu'FK!xs&}O2SFLQ!%yul!,qN%FM!$$m2!'oG$!$2q4]!sV%N!$5;1FO!#q&5^!$5;5FP!$%,;!$Si%!#Ge,3SFQ!$58hf!uE:g!tB/SFR!%yu_!s%%!%/94!%ym'SFS!sE&!s/+3^QCt!%Ml3!%MnP4O4SFT!1OJ-!%L2-FU!%01-!%L21D>!sR1VO!%yy4D:!sJ/!%0+'D=f:QD@!%Lf~!%Lf@!%J-'!%y-Y!%[N$!10t+!%Lce!,c2%WQ!+g\%`!/5xi`!+j#O!%}dZ!42u,!2,]/Q9f!tCE!,dIr!%KSD4VQ<gO3!,gD+4V!/5`,K!48X,!%Kd~p!%K[4!%KRV2!#8V,2!#8V$!%KM/3Q1yf9f6!#D\$uf7f:!sV%DGf>O2Q9n!s%$T!#?['f7Q9pO2!s0%1ff8!10S$!#WE,!s+G!%K<g!$/\-mO!$/\%FW!#75$p+01[O2SFX!sH/[!s0+!%}LF!sj$!#>:%mO1p,2P0!%KX%2>p!,OKI!$$x$!%3$~!%3$}O8QF;fNO6Q!2JP6EJ!#?,$Y!$EV;F!&qC%eQF6!$O[+{O1QE}O3SFZ!s^,!2JV2!#KU+~!#KU8F1O2O1SF[!t1+DQFC!#@Pk!2CO$F\!#@P2Z!#>1,!-3>/000SF]!#@>5\!#@>6^!#@>;!&S+$F_!#@A2`!'l,J!/t;T!'kBP_!#5DDQ1MQ95Q!'j^&SFaQ6D!ub$!+vR%!$;[4127!#[{,p+029!'jC,!$4--!%P-~!%P-8!&D0%2:O2!y}gF\QF]QF^Q!xBJ!#E]Cd!#E]9e!#E]-!%U$I2!|s,fNO!%T|~!%T|y!5%S%!,\h&F:Q?cQ!#SC+tQ1zQF=O2!s1'G!%TQB1zQ1z!#Oo&z!#P{'FIO<QFJQFKQ!#MRdFMQFOQFPQ!#K`^!#K-y!$M|+l!2Q,,!sM2!3_c$aQ3h!#4m$b!&F823iO3SFcQ3p!2Qr5!#K_O3zO4SFd!%p?+7f:QD<O4O4f2Q!%qD5FT!%rk+!sX%1!#KA/!%p}/!%qN5FU!#KTv!&E_B!#Ik$!%q<ECz!1Txf!%pg$!$QZ+`O3SFe!#K,l!$Q8+F!#IIC!,p_D!%U2,!,nb&!#HR~!#HRT!#Z3%9!#H8'2!%m-'Q1tf9Q1!1Q7,!sG$:!4QA$5!#HY&6!sc%t!%m'$!#Hb%?!#Hb-<k!#HCO!#HIpFWQ8l!#GH%!#H/Z!#H&+Q1z!#H$/Z!#H,J!#8k$!%T/~!%T/~!#9y%!#?>$6Q!#G6$!s:%[!#:a/1!,pK+!#gO-g!,o\-!#;&/fQF=!sQ0h!%hx-FG!sB0i!%hwEFhQFi!#e8b!#<$&!x{,!y+,QQ!#oc,O2!%ht0!#<V~!#<Vy!#3/D!#<\4!#;}'Fc!&[s+<n!#`J&!#<g5FbQ@7!#<>^;Q44O4!#`t-;!sH'yQ1Mf;O2f;!%h]0!%j89!s^'D;!sW1!s421!sc@!#=7'!s[-!sg23!sa@9^!,JK/!u12!#b1sfQ!%j;>DCQ!%ifH!#=1N9JO3SFj!#=1f9JQ4Y!t$&8}QCw!#b7h!s}&!#>0+k!suad!,yJ/SFl!#c1Y!&/o<?O6O!&/l~!&/l'!22OQ!-Gp%Fm!,|D1O8O8SFn!#b^~013:i3;5__x1!+ff$!sS%!&/JW!#by'!&/:&1f:!%n@&<!%n@'!s@$;!#A>$3O2SFo!#AA$4Q1yf:f<O!$kE':!#:i&f4!&/Q4>O2fB!&/N4<jf;O2SFp!&/QY!#Ave3;!#A|-!s+$c!#B&$1!%Sl%1|O2QFX!#B73b!#BAF!/eP-!#Ts'!#BD,fMfNfT!#BC'Q!#BCJ!#AA$!%oL~!%oL~!%oL$F!'vK-!%oK%!#BQ-fQF[!'V+%NO2eO=!%jxFLQED!/^$4!$fe=DN!$f`1Fq!$f`+Fq!$gT+Fr!%o@\2S!%\g5Q2:O1SFsf2O3SFt!%oAAF!3Qr&3!$g/:!1jg,Q!1jM0!$2x%!%niWMQEG!3l54!vo%!vI$O3SFu!%nf&Fv!v<WT!v<4Fsf3O3SFw!%i+AFw!v4@5pQ:9O3SFx!v7&SFy!+$<0!v::!$7N%Sp+02R!}P$!$=CY}!$=C1!'H'22!'H'+}O!$=C,PO1!$+3$zO!y5${!$=@<Q1yQFz!#Hw-!$:V7F!+Qh-O2Q1_!s9$!$900f!1j0CEG!+=b&!xZYV!xZ75O3SF|!xZC|!xZ/FyQ!1hx0!x73!u<>PQEG!+;=22Q!{++!$Tb%!%mhN!y,$!uM46O3SF}!%mdAF}!uM3K!uM=!zV&W!vh$p+02U!zVYp!'d?%!zY/T!zY3!'u$'!sT%!z\-T!,/U$BO2SF~!z_$G0!z_B~!z_DG0!z_4G!0T-6!x@7RQEG!+8|24!x@3!%mBO2Y!x@78O3SG1!%m>A!sG$!x@0R!x@7!u<5SQEG!+8$25QFu!%lF\2Z!%lF3Fsf9O3SG2!%lBA!sG$!u<0W!u<5!zN&!yE$Z!vT%!zN\F!zN2X!zN3X!zN/F!zN/X!zN%FO2SG3!zN%4!zNAG3!zNE4!zN54!zN6!x21UQEG!+6Y27QFu!%kj\2]!%kj3Fsf<O3SG5!%kfAG5!x23_!x26!%jqR2^!%jq3Fsf=O3SG6!%jmAG6!t_3f!t_3!yi&_!t7$!uu%!yi\J!yi2\!yi3\!yi/J!yi/!,=h%JO2SG7!yi%8!yiB7!yiE8!yi58!yi6!%j:O2a!%j:3Fsf@O3SG9!%j6AG9!wU3p!wU4!tWNb!%i;3FsfAO3SG:!%i7AG:!tW3!1aT/!y++c!t5$!uk%!y+\N!y+2`!y+3`!y+/N!y+/`!y+%NO2SG;!y+%<!y+B;!y+E<!y+5<!y+6!wMKd!%h\3Fs!%hXKFs!%hT/!wT%!1a@0O!%gYDFs!%gU/!sl&8!sl/!x@&gp+02fp+02e!x@]R!x@2d!x@3d!x@/R!x@/d!x@%RO2SG=!x@%>!x@B=!x@E>!x@5>!x@7!vb%;!vb;G!vb5!1_X/!$Yx/!uw/g!uw3g!uw/U!uw/g!uw%UO2SG?O2SG@!$Y^&p!1hP&O2SGAQ!$]T'kp+02jp+02i!wy]V!wy2h!u$3h!u$/V!u$/!/6M%VO2SGBO2SGCO3SGD!w|BB!w|7SGE!x#&Fg!wl$D!wl3pB!$cB0G@O1SGF!v+N!t1+1f!y5'C!w%/!%kc%SG!#ra-!$c_9!%fg1Fs!v~,!v{/UO1QG@O3SGH!v/=?!s7-SGIO2SGJO3O!%e_,<G!$`@,f!0j9%QGJ!u4%FsO1SGKO2SGL!$>I%FsQ!sj$!$>B&1RfE!'V`$!{G-G!52C$3!uC,GDO!1WQ0G!$aJ$GM!|#0ff0QGK!v0&!%g$'QGG!$?o'!yo'GC!tS-<!#N00fQGG!sm-!%hW-p!1lF&!t[0H!t[&N!sm2!$_b'j!+-N%Ez!tj3!sw$Q7~!s-%!$aZ1i!#3&/SGOO!#eG%!sT%GOO3SGPeQGP!$A9j3!1@l'!$9b,3!1WT93!1WT/!s+%!$AB43!1ACM37!u_%QO!%\ai!u</!1AF93@!u</!%hfI!$KK&3FO!'bx-3!1>?'!s0%!$&/Dp+024fLp!#Ta%35!%hx~!%hx~!%hxG!}e3!|0,i!#7X$W!|30!}0&E!/sg,!-/M1!sh-k!sh%Y!#5p%!~`1!w>+7!#Vd+!||3j!||2R!||/XQGRO3SGSeQGS!||l5!||76!zf-!{p0!|m98!|mN!1B>2!|jl@!|j:A!t?/SGT!'<VD!$L8T!$Kn,!3yaDQ1MQ24!3yR1!$KK-!$KF+!+|eGSGU!s/$!|x~!|xY!#:&>!{7$!#>,/!|=%g02H^p,!%s'^E!#Bc+!}G,SGVfIf=!$wx+g!0%s%!$wu0!s_'l!s_%ZO2SGW!}}+Yf[Q@Mf4!%qu2Fx!#A:%!%qV3k!~/2X!~//YQGXO3SGYeQGY!%aBv!|{%!~;39!|7::!#<9G;!~JN;!~J7!~>IGTQ!/c8^!s%%!$4c2cQ!3\66GZ!$4d=<p!0|R+!3>B/<rf3Q!'h5$SG[!'HQc!$G&-V!$k-iV!$0t+!0vL&G\!t$nF!srJ!%qqD!&y#]!-W1O!$0YrJ!vZYDQ!wN-!sS?G\Q!/dQ6!$14y!$K4I!$Jv$!'iw$!%3E%uf1Q!-1G$u!&wh$QE@!'Xa$1uf5!-Wa&!/Qk0!'jb$!0{K$G]!#4@$G]!/dwV!#<3'!s+$!'jZW!%nG+3H!#5u'o!s5&!#H+-!0W5'!s0%!$/r;p+026!sx,!#8S'fLfop!/e3%37p+039!'YYQ!$^N~!$^Nk{Q!$^Q$GV!xG&V!-<E&OC!,7Q?FrfF!#nV00Q;|!s:&!#sb%!%n&31yQGW!+f?+4uQ<1Q!,516!{G$!%m;@KQFufG!tQ3<2!s:&!tQ5!1R4+y!$6-+p!$rf%G^!te1!1R7-1!%M30!tp/!#ZT$30p+02!yE$n!#]Z\!&A[12m!#]Z2!&P3'!u'&QG^O!%IT4!#Z72^!#]@6!#\21!t+&!#W^+!&B&%!sr0_!tR0!#D6%!%kh:MQFu!%qy4<2!s:&SG_!wgGo!wg%]O2!wd3!%pA0SG!2Zr%!tW5NQFu!2%V21Q<2!2%H+!%jR7!tT-30!tT%^!tT5!y:&pQ!4hf7!y2%4p+033p+032!y2]!%qb131!y2231!y2/_O!#cf+31!u4%_O2SGa!yFFa!yFI31!yF/_!yF:!tf,!yF-!$/e2Fu!%on23Q<2!%o;0!%ie7!uY'3!uY%a!wg<zQ!,-y6Q!%i?;!t#'4!t#%b!t#;70Q!4hS5!xf%8!#9/'6!xf]!%oW135!xf35!xf/c!xf/5!u2%cO2SGb!xfFb!xfJ5!xf/c!xf;5!xf6!%hq8!t~'7!t~%e!w2<;Q!,+-4!sw-A!sw38!sw%f!sw<?!'/n2!%bB%3<p+03;p+03:!x%]!%mN139!x%39!x%/g!x%/9!u0%gO2SGc!x%Fc!x%J9!x%/g!x%;9!x%6!w&&D!w&3:!tx%h!w&<I!'&O2SQ!1XmbV!tv&<O1!uT0!2?y$1j!uJ0SGd!1Xv0Z!#kF%eQ!%OG<!sx'=!sx%k!sx2!+D=%!#Vh$SGg!%OH4GdO2O1SGhQGgQ3!v$$GhO2QGefAO6Q:tQ!1X@0Z!1UI$Gi!tc3_!tU&!t>/!-`Q+fx!s^&kQG!-`g0X!s?&l!s?22@!s?&m!s?3\!s?&n!s?23>!1XK$Gj!|b$QGnp+02W!1WV&Gm!v@$!1WO2!&LV$O2O6QGlf~Q<NQ!1X;%Gkfg!sT3!%2G$!sE%ifE!sE3!#ZT,<UQ<V!#Z\33!$%%0SG!%b3%!#Z\$jQGoO3SGpeSGqQGp!#ehk!+ww$Gr!#ZV2!#K_+!#Y\0!0yW%!#L}-SGs!#ZY5J!%205Gt!#Z\;J!s~2!sU$u!#f'hR!uB:S!tB/SGv!&N+\1!#[H6!$~U'FbO3SGw!#[V+SGx!0+G0!#[Q4Fd!+03/!$h\&D=f:Q!%JI7FT!$}\%!$}s5D:!$g>$SGy!#\&k<s!%Co$!#Z4H!1X}D!3pXb!1X},<sQ!1Xop!%Iu'SGz!u`D!0-H~!0-H'!'mR-!#[^8!1WeN<g!x:/SG{!#[B4!%#^~!$e1E!#[M%!$d[$tf8!&Ps${Q9nf<O2SG|!sI&3Q1f!$e4$4!%HC&!~i$!%<A%!sR$}!$dc+DG!sk$R!%$=%fQ1ff:!'m@&O!#[aX!#4n&!%#i_!#|a-Y!#[[%SG~!s8/[!s0+!,tO?!#9I&p+02G!#>R%!'GM$!s0&fLp+03Fp+03Hp+03Kp+03Mp!0-}M!%$--!#[w~!#[wj!#<0dGrQGsQGtQ!#:A^!#9ga!1X;M9!%]?$H0!${I-!'ep-H!#9Z$!3gq0!sc&!#9E2!'en&<_!'eYT!$wON5v!#7iK!$v'D!+Tp,!$sX&!'bZw!#4xAu!#iA$7f1O2O!$r<&1!'a|'!&^^'9R!$kv%!1W]$f9!#48K!'b%[f0Q!#3f0b!s0+!$q:G!#3f1p!+T8%3=!#3_$!&^S~!&^S~!&^S;!1WnDW!#ap26M!s:&!#am4!1Wn3Gf!#MO,!#Qz$3Q!1W-RX!tP4\!25[0!1RhB!#PS&>!x?%l!#Sq6>!to/!1V@53!xu$@p+03?!#W0\l!#W01!&?a23!$J''!tw'!#U6'!u3,SH2!#W0DH2!#W0I>!#W0-l!#W0:!$Kk7!1Wa:Z!ww6!s:%SH3!wzR@!um%n!tc7@!wz-!1WJA!'R311Q6\!-ex+1!1WJE!t^'A!t^%o!t^7A!t^/!t\%!yR%Ep+03Dp+03C!yR\20!yR2!&@Y23B!yR-20!yR/B!#5/$0O2SH4!yRF4!yRJB!yR-20!yR;B!yR6!wi1DQ<2f!'Q613Q6\!s:&!#hG4!1Wx7!td'D!ud%2!tZ7!1Vg-!1WaM!t%'E!t%%3!t%7E!t%/!1WJ'3Ip!#Ei&G!xj]4!xj2F!xj3F!xj/4!xj/!2T@%4O2SH5!xjF5!xjJF!xj/4!xj;F!xj6!1XFC!t1'H!u1%6!t#7!1W4-!1W~E!sy'I!sy%7!sy7I!sy/!1Wg%3Mp+03Lp+03K!x,]8!x,2J!x,3J!x,/8!x,/J!u#%8O2SH6!x,F6!x,JJ!x,/8!x,;J!x,6!w+&E!w+>K!u'%9!sy7K!w+/=!/Wb$3Pp+03Of=p+03NfgQ!1XG1!vy>;!vy2!&Cw23M!vy/;!vy/!&uI%;O2SH7O2SH8O3SH9!w#B!$l;-SH:O2SH;O3SH<!w0;M!w0/!6'`$H=!v87!tx&SH>O2SH?!/ZV33O!/ZV$3!&b`0p!$$/$B!s@,SH!-m5+=!1kT+SHAp+02\!t#&!sK,p+02Q!'a<$!sh+BQ!sT%5!sT'B!sT-1iQDTp+01!6#G$SHC!sT%!1ZB'HC!sT/JQEG!sT/DQHAfr!sQ'D!tz+kQFu!tz+EQHAfc!sK'E!sK+N!1n1,HA!1Yu0O6Q=Nf[!$j/J3!3^G%HFfgQ1PQH<O1O:SHGeQ!s&'!spE!sc+?O!1X~'M!xY$Q1!19g/!3-d&!1Xt9!yE'N!,N}%HH!y85!&HO%SHI!1Xz,\!&?}5!z@4!{c'!zz/J!z6/SHKO!1Zu3!tzFp+02<O2SHL!t&0M!u$3N!1Z|E5RQHKO1SHO!$iU$!1[%&H=!$^i$2;!#n+2MO!#n+/HPO!#n++2;QHPO3SHQeSHRQHQ!#n+k!1-Q$HS!#n+2!1-Q93!1-Q6H!5@G53!1-Q6H!5@G;3[!s~2!sU$V!#n+hc!uB:d!tB/SHW!$^xRj!#a=&HX!s8/[!s0+!$^{HX!#`~$;!w=$!$^{~!$^{~!$^{>SHY!$U+'!1cI4QH>!/iI%HZeQ!s&'!sT<=VQH?O1SH[O!1cr5H;!&RS%SH\Q=!&W$0H8O1QH=O2SH]!#4~+!1cR2f0!sf&!3l&%!#4F,!#5a2!1d53HH!sb&_!sb5!xj,!sf>L!#6,$`!se4<Q!1dd;HM!sT-YSHa!#}_+k!$#|$HbQ!s<,!s_-!,Dv$HcQHa!#4t%HcO2QHbfRO6Q=]Q!1d8%Q=cO6QEz!$bY/!#45dHSQHTQHUQ!~F_HWQ!$]V~!$]VTSHd!#85$!{[/!1`h2H]!y?&e!x&%e!z^$9O1SHf!$rG-2;O1Q!#CR$g!st>f!st&h!st+!sO6H\!t:/<O1SHi!t:&EyQ!#D#$j!t3;g!}'&k!sj'!|g&b!}$$SHlQ!1a-'!1`|7!#E~&!#<T-!&fm-SHn!{&/o!zl,H:O1SHpQHo!zb'pO2Q=qfBO6Q=sQ!1a30HpO3SHqeQHq!1a-0Hl!ur&b!ur&rQ!1a%$!ur+s!sn/1Z!sP$!uj$t!uh0i!uh&uQ!1`D%!s:%8O1SHv!s:'<Q!1`N@!#?2&!uh,w!}l/={O2SHxQ!s<-!#ER$!s?%y!s?3i!s?&z!s?22Q!s?&{!s?3m!s?&|!s?23O!/sc$Hwp+03FQH|p+02h!/si&H{!x+$!1_C2!'V>%H}O2O6QHzp+01PQ={Q!1`W%Hyfx!sZ3!&<5%H~!sH%xfV!sH3!$0o,=~Q>8O6Q>9Q!1`N;Hv!{F+i!|Z%I0Q!1_u$!|Z2I1!si:I0!|O1!t/2u!t//<O1SI2!t/&!y['I3!t$:1i!yc%I4!|O2l!ye%I5Q!1`N%!s:%8O1SI6!s:'<Q!1`X8!y]$!y[,I7!y[/>AO2SI8Q!s<-!y[%!s?%9!s?3i!s?&:!s?22Q!s?&;!s?3m!s?&<!s?23O!/wz$I7p+03EQI<!y[%!/x$%I;!y[%!1_M1!y[&I!0#+$I:!y[%>AQ!1`a%I9fx!sZ3!y[&I>!sH%8fV!sH3!y[->CQ>LO6Q>MQ!1`X3I6!xH&l!yQ&?Q>!#7,6I@!s_3?!yG0!s:%5!ss,!y=$A!ss&!y=+B!sl21l!y5&C!y30o!y3&DQ!1`N%!s:%!y3$E!s:'<Q!1`X8!y33F!y30UO2SIGQIF!y33!s?$H!s?3i!s?&I!s?22Q!s?&J!s?3m!s?&K!s?23O!/{}$IFp+03DQIK!y3&!/|'$IJ!y3&!1_M0!y3'L!xW%I!y3&UQ!1`a%IHfx!sZ3!y3'M!sH%GfV!sH3!y3/WQ>`O6Q>aQ!1`X3IE!x>&o!y3&NQ!1`1$!y33O!s_3N!y30!s:%D!ss,!y3$P!ss&!y3+Q!sl21o!y3&R!y3,<Q!1`f53Q!/~60IS!xa0hO2SITQ!s<-!xa&!s?$U!s?3i!s?&V!s?22!t4%SIW!s?3m!s?&X!s?23!1^a$QISp+03CQIX!xa&!0#[$IW!xa&!1_[0!xa'!&M~$IV!xa&hQ!1`o%IUfx!sZ3!xa'Z!sH%TfV!sH3!xa/iQ>rO6Q>sQ!1`f53!1dS$O3SI[eQ!s&/!wF&x!wF8!0$e-I\!wF0wO2SI]Q!s<-!wF&!s?$^!s?3i!s?&_!s?22!t4%SI`!s?3m!s?&a!s?23!1^F$QI\p+03BQIa!wF&!0&2$I`!wF&!1_@0!wF'b!vj%_!wF&wQ!1`T%I^fx!sZ3!wF'c!sH%]fV!sH3!wF/xQ?2O6Q?3Q!1`K53!1d8$O3SIdeQ!s&/5oQ1MQHlQ?7!#KLe!${B:!&RP$!#Xd1[!#VH9\!#Xd4!#Xa5]!${BM]!#X^4!#M/J!u#/b!u#:!,RO/!${qw?=!'n[<!${7a!+pk$!&+z'SI!2tC`!$4T$!5G3+I!$CTC!$z0_gO7SI!+q[C!4p\~!4p\+!1Lmn!57L$SIh!vf+i!sdAIh!$z<~!$z<^1!$z<$2!#4,$j!-FH$9=O2SIkQ<u!&+,$!-F]$!$z9%o!1M%81y!4p$%Ilf:O2SIm!}D%Im!$zG~!$zGH!/+W$!#cAK!$EU7X!sr,!&g_$Rp+03Yp+03!sq$^!$z;~!$z;~!$z;C1|QH!/I|%H:!08%&IneQIn!0+G,Hl!sI&l!07}'HrQ!#Vi$!sJ+t!sJ&t!1`S1H\Q!1^J&f!#np9!#w3+<!#{=:!#nt&IoQ!1a6'!#yz=<!#yz1!';?2!#W`'2!sT%2QHmO2SIpO3SIq!#yf=HnO2SIrO3SIsO1SIt!1a71HlQ!1an1Ir!#fJ&IuQIo!1ai3!#fD$!sX%H^QIoQHn!sI1p!#f-&!sK&_QHI!sK4!#eo/!sO&`QHN!sO/!#cs~!#csP!$]gh!37r&Gx!&Gd7!$\Ca!,-{%!$\C'J!$ImK!1cFD!$\Ca!,Mr%!$\C&!1c8M!$[n~!$[np!#=IKFmQ9KO3SIv!%8\GIvQ4YQFm!#=F;!$\@~!$\@J1!#<b$!$2N%t!3`y$Q!$\<'6!$\<'3!$\<'!$\,4!#=V'!&Al$SI!%9R$QIwQF!1cYZ!#=SZ!$\32!#=G:!1crD3!%U5-!#=T%g!#=T-3W!#=T'\!#=T%!$[y~!$[y~!$[yD!#88%JQHOQH:O4eQEzQ!#qr/!sH&eQH>!sH&HfQHg!s@,h!s@,!s8&\!s8$l!sR$!#=~%HiQHj!sZ,kQH[QHt!1dA+I5!z{$!1dA5I!$:W&2!#:M/ID!sW&!zd&lQIrO1SI!,~a%IxQ!1d7-!s['6!t4<q!t49E!t44pO1SI!1yh%IyQ!1eE13=!sT,I!,tT$!tD$!t6$IE!t1%eQINQIOO6QI?Q!#dz$!sZ+?!sZ&?!sZ'!8-/%!#B,,I!8|]%I5!sJ'D!s~+PQIQO6QIAQ!#e4$!sZ+C!sZ&C!sZ'!8+B%!wG+DQ?]!ul,?]p+03!1gb,IE!sg&E!1dK'!u;'!sJ,N!sJ&N!sJ+!sB,D!sB&D!sf,!t{&!sJ,R!sJ&R!1eW1HuQ?a!s2'vQ?ap+03!1g;,HvO2Q1tQHv!0JX'I0Q!#oG$!t'+0!sJ%I!1f=&!#Ew-u!sf&u!sf,2Q!#o,$!sf+4!sf&4!1eW1H\Q!1eD'!$&1%tQ1zQH^!yc1!#Be'!sE&_!z&2!$%P/!sI%`!sI+!#BY~!#BY~!#BY0!#Xn4!&co'!$yQ%l!&yJ0cO2!-@=$Iz!&d6/!-W\E9]!$y_1!5Ov5H0f9Q9c!1f2R!$yBK4F!$yBN!#C9C!%UDM!&vDE0!#C-~!#C-&!#BdE!5n1K!#Cz,G{!#BR~!#BR$!#BLD!%T2+7f3!#BI$uf4f8O2SI{Q5{QG|!#X_&RQ9n!%Su$Fp!#X>~!#X>,e!#AcC!#X+Kg!#B>+!$<T,!#A^%!#AK<!%j`&!#X4~!#X4~9!#AC3!#7>%eO2!#A=+!s:&hO!,a4'H\!sF$!#A%%!s:&k!#Wy21!&wz%ItO!1h{5!#U_$!sJ$QIuf!1iG7!#9d+fQH^QHn!sK6!#9l/fQH_!sM9!#9t3fQH`!sQ4!#9|~!#9|m!}_3!%sQ2!#8K$?if1Q@8O4SI|!+Z@`!1j-'!,t62!#5$+!sfEFm!#9'&!#go$K!5}5$9JO3!s|2!#5CZ!v53!z?&f3!,ZJ&t!#_?%!-2F$!#f8%4!0lp&!,sc$!#4?Ff!0]O+!#N+>p+03N!0lL~!0lLpp!~q=fQHe!#d7%N!~y3fQHh!sB/!s:&\!#dD%!sV%!#M<1!sJ&k!#dD%!1jh%3<4Hfr!xM$3<i3=2G!&qQ$=!0Y9D>3HK!s_%>!sSE?4Hms!sT%?!0YAD@2R!sR%@!0YAB!sX$gi3A3E!zi%3A!0ZnGj!sLH!1l^C!s+$l!0[6DB3D!1h}$3B!s+5!&<x%!&<s$!#~~$!$g&OGH!#gC=GI!$ev'SI}!#ib+GA!sL0F!#hH$!s$$!1QD&GHO1SI~Q!1QB%cp!&=1,O6Q1g!sH%J0!&:_/!sH-!uNJ!te/J!'3V-QI~!te2!w6$n!xV$B!y]EC3HM!0at$C!x]Hp!sLH!1pLD3D2m!tF%D!y1?!sx+!1prD3E2f2!yD$E!$OT2!&#~1MO!$]B/J1O!&{N&zQJ1O3SJ2eSJ3QJ2!#<b_?8Q?9Q?:Q?<!'PAh!$[P92!$[P0J4Q!&/:~!&/:WEuQ?{QEtQ!vt~!vtOJ4!$,FnGw!#SV3nQIzO3SJ5!#SC>!$,_D!$,2D!$+]D!'2#D!$,#D!$+`E!-9d~!-9d+!-=OK!$,2D!$+OH!1j9/!#R[~!$+QIIjQIkQI{!&#J-4!#~@&J6!#RV0!#mb,G]f;O2SJ7!#3H$J!1W}W!s+/!$+7i2!7d[$J8Q!$hg&2!$hg'J9!s8/[!s0+!#SFG1X!t/,fLfQp+!3n|%Yp+02[!#SEO!#59$!&I#~!&I#t!#??$!+98$p!3Ti%!#AgAEvO3SJ:!$|,-E{QF5!#A-5J:O1!#A'%!s_&!#@|$!s>$!$_}'!s>&!tYJEx!#@r&gQExO!+FX$!8Iy$!tM0!+Hi$EvO2Q!1kB$Ev!#9N~!#9N91!'k{x!#5Z@!&91$!1wg,2rO1!#coK!&H7,!1es&!&H;DFa!&4P$3LO2!0Xb%@!$95%!#3H=!'m048!|g+!&Hr-!tC%!'m:~!'m:;!#5s$!'m=%!$4#-!+M1,!1b08E!#}#%Ew!1b0?t!s+$Vi3F3Hw2pB013F!1b0&E!,PC/!'4D$Ej!+N&<H!+N&4!$hd&2LO1fyO2SJ;!+N5,!s3$O2g02Ii!}4,fI!}6$!0nN$Es!%-W32!%-W%2!%-W31!%-W%!s@&SJ<!tm+IQEH!3yE%SJ=p+01!%-W&!sK,p+01!%-W%!sh+>QJ=ft!sQ'>!sv+hQDT!3zQ&J=f`f2!3_y%A!3_y^IO<SJ?eQ!s&-fX!&q#K!%,v%J@fdQ1PQErO1O:SJAeQ!s&'!spE!sc+s!%,v$F8Q1!+G^-!#QS'3SJBeQ!s&'!sJ%=V!s^$SJC!sM,!$y30Eq!+F|'zO1O1SJDO2SJEQ;N!sN%f!&Y},8!+F{<0O2SJF!$lN,!$T<+fh!$w9$J!4R//FA!$V2'JH!sR'!t'6!+TH&JIO2O1SJJQJHQ!$o|$JJO2QJGfMO6!1e#'!+$1%JDQ7~fz!#JX~!#JXn!%&F'!#@KK!#Q\+!%&4+1!%&4$!#@?&!%&4~!%&4~!%&4>JK!$Y''!&aJ4!yF'Q!{&%!&me%SJMeQJM!1jP8JE!$oF'g!}V$SJN!+-=+zO1QEqO3SJO!tE;g!|o&P!$oJ1b!|h$SJQ!|L,1RfJ!3[E6!1o''!1j#$Ep!u+%ReQJR!1jB0JQ!tz&b!tz&S!$ww%!tz0T!tz+!1jx'!tr%U!tp0i!tp&V!tp2={O2Q!3Y_+!}}/={O2SJ!$k@3!$x4-2!$x42J!1i10!$wD%JYQ!s?2!$wD%JZ!s?22!$wD%JXp+02FQJZp+01!$wD'JYf{Q={Q!$w-%JWfO!$w',!1lC&!$vp%!v4&SQ>0O3SJ[eQJ[!1k~8J!1kv'1i!w2&\!$vW'!w2-]!s|/!$uR0!w:%^!y-2l!w<&_!w<2>!3WD4!w@/>AO2SJ`!w@3l!w8'!w6-a!w62!sa%bQ!s?2!$tw%Jc!s?22!$tw%Jap+02EQJc!w6%!$tw%Jbf{Q>AQ!$ta%J`fO!$t^,!1n5&!$tK%!v8&YQ>DO3SJdeQJd!1mz0J_!w+&l!w+&e!$t2'!w+-f!sr/!$sA$!v|%g!vz0o!vz&h!vz3U!vzAUO2SJ!&1g3o!vz6j!vz3!sa$kQ!s?2!$rf%Jl!s?22!$rf%Jjp+02DQJl!vz&!$rf$Jkf{Q>UQ!$rP%JifO!$rM,!1p#&!$r:%!v-&_Q>XO3SJmeQJm!1ol0Jh!vz&o!vz&n!$qy'!vz-o!sr/!$q0$!vz%p!vz,!vG'hO2SJ!%-i/IW!v;,r!v;3!sU$sQ!s?2!$p@%Jt!s?,>uQJrp+02CQJt!v1&!$p6$Jsf{Q>hQ!$ox%JqfO!$ou,!1q#&!$ob%!u=&fQ>jO3SJueQ!s&/!u?/wO2SJv!u?0`!u?,w!u?3!sU$xQ!s?2!$n9%Jy!s?,?5QJwp+02BQJy!u?&!$n/$Jxf{Q>wQ!$mq%JvfO!$mn,!1qO&!$m[%!u?&lQ>yO3SJzeQ!s&/!{T%JQQ?7!#@ne!$lz92!$lz62!$lz-!+?^/!$lk72!$lkB!+Zd/!56bY!$l\92!$l\r!&i%,!,[&a!$V%$!,Zt'SJ{!#T1B!2P_D!,ZJD!#f,O!3IF+!$h`~!$h`CC{O3SJ|!&ci$1O2SJ}QE?QE@Q!#c:-!$C;+lO2SJ~Q1uQIl!$h;~!$h;<J8!#I9b!#b^-p!-\T%!#baI!$h+~!$h+~!$h+'Ep!#Xq%p!#hj&K0eQK0!$I3,JQ!#hY%Q!$g`'JSQ!#Fr$!sJ+U!sJ&U!$h+1JEQ!$h+-!#SG%1b!+vj$K1!$dS1!#I3$!$Q{$F:!sV'!$ej2!#S#$!sL%JF!s|+E|!sM+!#Q;~!#Q;n!}6+!/@>r:!#q;9!$`Z\L!$`LG!$7R%LQ9:O!4`r0!$6VP!#4H,tQ!1{l$!#p5,|O!$6L'|Q9=!$6>&!#3V:f0Q22!~I3M!/Ad~!/Adw!{W&I!{W,pO4eQJDQJK!$[A'JL!sE0SK2eQK2!$\%&JE!sD+JQ!sc$!~$&JNQJO!sk,PQJCQJU!$\-+!#MT%!$Zx5E~O!$Zx6!#J1%!wy+lQE}O1SK!1B@$QK3!$Zx22!$Zx,!3~?+!#?N$!s5'!#?U/!%ds$K4!#4d$5eQK5!#4d-_!#4@%_!s[&Jh!tt%eQJnQJoO6QJeQJ!3?G/J!3?G%Jg!sZ'pO!$Zc/Jh!$ZW$!3C;/!t[,QEAO2SK6eQK6!tY/h!s}&h!$Ym'!tQ'!sJ,!#7-%Jp!$Z91JV!$Z,$!3BB/!40'+!s8$!s5'!1~<&K7eQK7!tP/!1~8%J!1~8+J\Q!#SQ$!sJ+^!sJ&^!$Yv1JE!$Yv'!#bx%tQ1zQJF!x`+!$+[~!$+[pQ!#A6;!$+[,D9!$XTO9Q9b!$XO?!s1%DJ!/#i1!&@n4H1!&@\iTQ!+P+K!+OWg!$X9+?!/nex!$V/U!&0D$E?!$U~21t!+p5%!#Ex~!$Uu/!#Eucg!sY+z!#h=,!3hM%!#EsD!#:z$!#;-~!#;-p!#:o&!#3n%LO2SK8eQK8!$UV&JEO2e!#:Q'!s:&P!#EK21!$UV%K1O!$T>5!#gM%!+3c$:!$UV7!#5D+fQJFQE|!sJ1!#E:~!#E:n?lQ!3;\0j!yo4p+02N!3;W~!3;Wpp!y>5fQJL!#L;%NO2SK9eQK9!$Os&JE!#L3%N!#L'-!yV/fQJP!#L3%!2/79!#~c%p!#~\'!2/7<if?O!$Ew$!2/1%!sa$si3G2C!$O1$G!$H'G!3:TD3H3HK4!sy$H!syHt!$O'G!396C!s+$!38{/2!yZ$0p+01!17K?!#59'DtO!-s~:v!$O%1SK!+>]/!-NW%!,Q$+!$3>&SK;!$3_+K;O1Q1_!s-$!sG%QK:!,S98SK<eQK<!#9Z$!39qo!s+$y!sLHz!sLH{!x-H|!$N$G}!xTH~QC?Q?{QC!0Ps3PO!$Mt/K=O!$Mt&=QK=O3SK>eSK?QK>!&+5j!6Mj$SK@!/|t2!,?`91!%QU2000SKA!#de41!,?]6K!:Xy0!0Qa/!sF$C!$OTg1!,?N91!,?N0KD!#dz~!#dz0!#dM~!#dMZ~!#dM~!#dMCJ|Q!#d7:!#d+'!$H6[!$H0i!6FF%KEQ!$H0&1!,68'KF!s8/[!s0+!+lwEZ!t+,fLfVf}!}#$!|C$!#dG~!#dG~!#dG<O2!32f'!0bg$p+01Q!#:oGCEO!,oAB=!0j#%SKG!#;%3H!#;%4CE!#;%5I!#;%,I!#;%%!4|H+KH!#;%8eQ1bQKGO1!$-<+!t['!ug\1bQCBO1SKJ!uo8CB!uU/!0g{4QKJ!uU6!26a,K!26a%K!26a+K!0gy01O!$JJ1C@!$JJ'C@Q!#9rdK@QKAQKBQ!#8:^!#7`a!%1J49E!+n-965Q6!+n-L|!0J672!0J66!0Iy7!#W}%K!5J}0!#WfF!0`Xa!$M4$!7W>K!0GMD!%dW^!89G/!34p+!#:D~!#:D;!0`I$1f7O2QC|!$\$-!%[B$SKMO2!-R$/1!'$1+8O2Q1uf8!#:f~!#:f<KEQ!#:B0b!#:LY!#:B~!#:B~!#:BL!w~2=!w~%=!$Qz9CA!#E3$CA!$Qz-i3I3Hk!#Q[$!u,%!#J2$!#R>$I!#J8'!#6l$!#K+/!2S<'!2[%3!tE$!w~$F!3;~$Q!1/q%w!1/q;!33n$I!$RQ3fQC!10c&!1-O$KN!$RR,!s3$!35\'Np+01!/sR%Lp!1,c&C6!35\4M!35\%!'RO1j!16A%!s=2N!tl&!s=%fYf2O6fF!t~%!/+<JN!$P]$K!s3$L!35_%KO1O:SKPeQ!s&'!suE!sh,QC6O1O:efB!$;w+N!35_$KQQ!&Jf2C5!&K<%KReQ!s&'!s^%!sT6=V!t+$SKSO!35_2j!$Ox$KTQ1!'I18gp!1-i&!$<m,KU!$6~/M!+8P$K!wL$EQKTfeQ!5,r+9Q89Q!0gm/=]!t15!-&S&3SKVeQ!s&'!sV9!uD&W!$CX-<Q!2>75!u2'!u0-!$Fj0M!$I}$KXp+01FQA^fe!-n%&=qf9Q5rQ!-mn&!tX%q!t#,!/=P$3SKYeQ!s&'!sL1!tv&Z!w:4={O2SK[!w:7!34L'!w:4\!u02={O2QK!{2$DQK[feQ!4yd+9!$HX,!tb&~!t15!w:-]eQ!s&'!sV9!uB&!$Gl/!uD&>!{r$_!uD3l!wD6`!u:2>AO2QK`p+01CQK_feQ!4uM+9!$F\,!tb%>C!t#,!wD+aeQ!s&'!sL1!u$&b!t~5UO2SKc!t~3o!t~6d!t~3UO2QKdp+01BQKcfeQ!4q@+9!$D`,!tX&W!t#,!t~+eeQ!s&'!sL1!t~&f!t~5hO2SKg!t~0!t^$O!&600Kh!t|3hO2QKhp+01AQKgfeQ!4mi+9!$CS,!tV&i!s_&N!&3B&KieQ!s&/!tb/wO2SKj!tb8!&3L-Kk!tb3wO2QKkp+01@QKjfeQ!4jj+9!$Bv,!tb&x!tb,!&0^$KleQ!s&/!#]T1KO!#]T0m!#]T'8QKmO3SKneSKoQKn!$C2v1!;5r3p!/U;&!#[P5!;5xDp!/Q>%!&1-I1!&bf5!$CPU1!4j3-!0q}+Q!24nT!+O-%YO!24q~!24qop!$;O1!#89+!v/%!s5'!$;]'peQ!s&'!s[+K!4IW%KZ!$;='!z1e!y}/!5A\$KqQ2iQ8t!we%SKr!yT6!5A,6Ks!yW08!7'z2Kt!#Rt\D1!%JB`!%J2DDE!#O<B!0T4,!#OG9?UQDEO7!#O6\!#Nd3!$9l$yQ!3#N$!%IR,f3!2J#%!yh+yQAhf4O2SK!%d,%1fQKuf5!8xh&!#N=L!37/-!45&'!s0$!#MX'!0<D,oO!2vG$!$:x~!$:xv!#DN'QC5!}F-4SKveQ!s&/!sU%KWQKSQKZO4efz!$921!~#-!s5'!#6>/!4%,$Kw!~9%xeQ!s&'!~9,!36>%Kb!s_&KfO!$8Z$fyQ1{Q!4%i%!st'!$7\%SKyeQ!s&'!sr,f!sr&f!$8'&fx!$7t1!u#'t!s5,!$7t'zeQ!s&'!sy,!$7T%K!$7T+!#4$dKqQKrQKsQ!~w~!0?E2!4H-'1UO!0?E~!0?E~!yh-{eQ!s&'!sD%KW!wb~!wbtA1Q!35-0!4An'!#=y&L!$G]~!$G]w!#7Y%!#3c'!#>$/NO2SK|eQ!s&'!#7L%W!#=q%!354dNfD!$+{0i3J3!1=^&JQ5PQBmO1SK}Q?{QBm!y:`@oQ@pQ@qQ@r!y:]8t!%t1n!15<+mQ!%GK@!$B4/a!-9t3!$BD$!$B?3!8E&$!$B?,!0xg$!0Bb03~f!8Do0!$BGJ!5-GEH!#hIY4OQ8~!%tbE!:Pp~!:PpN!$UxD!6K&'!#~3+}!#jm+!$DC~!$DC?8nQ1tf6!+H>'QQ1Mf9Q!4s:&:!4s:'KM!#jy+!&M7-!+HE,!%Gq~!%Gq7!$Ds+!#?S'^!#?S%SK~!s8/g!s0+_!s0+!'kfG!#D{%^O1fnp+!3yR0+01Q!%Gg~!%Gg~!%Gg@!#~g,!1~+$p+01!-o;?K}!#90%B!#UQ$!#|>6!#|10!sS$!&K_1!9Z}'2SL0QK}O2SL1!#|?%!t,+!s>$!#U8$SL2O1SL3!#}97L!$#h-L4!#}94L3!#}94L!:-Z,L!:-Z%L!:-Z+L4!$#h0QL1!$#y:!v]P!2/J$L!-b$&1[QL!1kV4SL6O1SL7Q1bQ!s1%8O!2//EL!1s#&L8QL!-^?'!v:/!+`\$!v`2L!1rp-SL:!wM+QL:!{~$!s-$!vW,!$?D,L!$?D%L!$?D+L!1rw01QL6!vW:pB013!%DV$3!%dnDK2A!$Dc$K!$>`F!3H~D!sL$!3Hwi!sr$6!$?-F!3Hj?!t+6!3Hj4L3Hw!4'5$L!#t['!:}v%!{],!#t_$A?!#t_-!3<$0F!%H/'g02K@!#sb$!+;TZbQ!3<K%!3;%$fA!3/{^cfA!3/{%`Q!3/{$>!7F/>cQ!3/p8b!#iO-f^Q1RfA!sQ$!2Cr$1!+;A-c!+lM7b!sj2\!sj&r!sj%!3/mm!7Zs$!#dt,!2_#&!#dq/!2\g&!#<<-!#^@1fn!#dkA!:{_/!+vL_6!$SvB5xQ!:vJ$!#<O+f}O1fNfq!#MR~!#MRpQ1!-/L%!{H&!#WB%!{T%2:!#Vp$!#jwr!xW%SL<!y%0n!y%-!;#w/000SL=!xx3p!#d75L>!x{1~!#d71L?!xrKAjQ!2}JS!:1?$!;Zm%!s2$g!s,%_!s,%!:n5B}O1fjflfofp!'zm~!'zm~!'zm6!yUlL<QL=QL>Q!x5u!#oK'!wK$n!#oE~!#oEpOG!'}:=!;K#&5!/W$,5!/W$+!6Wo42!:Sp,!;8\+O2!,p\>5!0Tv$!s$+SL@!t<,L@!,p\+LA!2},4!6Y,E!0%n$!3::$!09z%O1!sX%1u!tw5!se%VQ5qO!/6F,!,m=36O!2|L$!6YQ3!6Q11!t=$!$z]&!+%H@CQ5F!:n7:!:m|'!v;$O3SLB!2jv4!6YxE!v'/c!v'1!:ju'6`Q!:j,B]Q:8O3SLC!uv&SLDQ!:i`>!3QmK!3Qj+!#;\-!3Qp+LEO1SLFQ1bQ!s1%G!#H}1LE!#IY&GQL!&0o'SL!3\#,L!3\#%L!3\#+LE!/<n<!wp6EQ5F!6Y|4!{c/e!yj%!3Na$!wr7f!wrQe!zw7!t30!x&+!#Cd$f!#Bx&!x3'LD!zc,!6TY2!ws'!u`5FQ5F!,{b4!zR&i!uP8!6Z~E!uP/!:ga1!:gN+oQ!:gB0!u7,pQ!:g98Q2Nfjfifh!y|Eg!y|6!,RN'SLIO1SLJ!y|$!s1$!3a/2L!2;1&LKQL!3a/+L!$QL,L!$QL%L!$QL+LI!y|<!w<1HQ5F!6Ze4!yv/!3Sg+!yv:!6[7E!wL/i!yv7!:dZ/!se&!:bO&j!yv=z!33#9Q1!2v&B:Q!31[4!:c|'6~Q!:cf0!t@+70Q!:cT6Q2Nfnfmfl!x}Ek!x}6!2\i'SLMO1SLN!x}$!s1$O!x}3M!x}'OQLN!x},P!x}-P!x}&!,}S'QL!/d=<!2sg@!vE$m!wx7!$M$$!3&+/!:_n'n!wx<7;!6V|3!wv'!sG&=!tQ8!:aN1!:a;'7>Q!:`}0!t8,?!+w'5Q2Nfrfqfp!wnEo!wn6o!wn,QO1SLR!wn$!s1$!/bJ2LQ!wn'SQLR!wn,!2pj,L!2pj%L!2pj+LQ!#8k<!uL%E!v=8p!wh7q!wh%!2}~-!:^['r!wh=I!+ur5!w:$!:_R&7KQ!:_<0!sb,L!+uU3Q2Nfvfuft!w8Es!w86!#_m,UO1SLV!w8$!s1$!0uV2L!3g:&LWQL!3g:'SLX!w8-X!w8&!,wR'QL!3f2=!vd$t!vd%!2{g/!:]_&u!vd=S!+tK3Q!:]H$v!sv%!;Es$!:\D'!s<01t!s2&!s@&O!:]C&!sL/SLYO3Q7WQ!:]3-!:]L/!sm%!s9$[!2v#+!2b4-!3z@6z!t'%Z!s2+!/RC$L!:],&LZQ!:YP'!s@%!:],E[Q5Ff|Q4sO5SL!:],6!#9N6|!$T1'Np+01@f~f}!y\;!:]&4|!yd6|!yd,!:]&,|!sC2O2SL!:]&,L_!yK&_!sd,`QL!:],9!xZ$!2_p+7X!w:&L!:\m/!uz0LB!ua-!:\m0!#ZM0O2SLa!s2-b!$V~,!s3$O!/Q[=!2r$+!s|/!2r-%SLcO2SLd!v3,~!sF-SLeO1SLfO2SLgO1SLhO1QLgO!&Q,%Li!/P`'!4zH2!/P`9Lg!%~m&!t2'1SLjO1SLkO2SLlQ!2SF'!4|xO5!7dI&@!u`5p!4?N'LmO1SLnO2SLoQ7gO2SLpO3SL!'<1$SLr!xi%f0!xc$q!y+,!xO'!%6p,1_!uB$SLs!u%N!t0'!v''pO1Q7n!/OTALe!v3]Lof!/OT8!v3&!tL$SLt!#wN%@!uiA!2y{$!t[^Q7!y`$u!t_=f0O2!t[COQLdQLeO!/OI,3!4kb&f0Q7mQLmfJfBf}Q!/OH$Ln!:Zy3!ur$!:ZW'nQ?z!#hX'@EQ@FQ@G!/,_7LC!#3+$v!$OT,8<Q@HO!'bQ'!/,63LuO1SL!0Uv%e!2Cz2!3eE$!2Cv0!zt1x!2C~NmQLx!/I1H!v$-!s0,!$QN%!tM,O<SLy!/IC&!tf1zQ!:Od4!2{@+MQLx!s;-!-nO'!tE/|!sR0!/Ic&L{Q8DQ!-eUa!$3D~!$3D'Q8fQ8jf0QK~Q!:>j'!5JL/!#d{=!:>j&!s'$R!&0<Q!9@'~!9@'r!25t%nQ1!'6,%Lx!s1%!25h?7n!{0&!/QsN!{d$LyO<SL|!25d-LzQ!ylh!$Y7:N!{]$!$Y71!8ss%!|+$!:U4/!$Y$8Q!#s;A8s!$XqX86!#h+G94Q!:/i3!47g$K~!}m,^O!:/i5!2N@$L}!{g/b!{qS!9H}$!{s$O!$u}Q!{s~!{st!%Mx_!4\R~!4\R+<Q!:+n,\!$$a,flO!:+n~!:+nyLm!#@t%~!2&T-LmQLxO2SM0!2&TEL~QM0!-z0bLmQLm!#<O%LmO2!#58%L|!2&T0!#4Yj!#;G~!#;G+9QQ9V!#;G'!~a1!#y=<!9tH,!$/Y-!9tH&!#;XK!~c~!~c~4Q@!#6P$zQLwO!9nR'Lt!$O#$M!$2l$!#Ht-!zh%!$O$$!zhBtQM2!1kkh@O1!s0-!#DG%!s6'!z}1!/%u,!z}~!z}wmQ9r!z}:!#:`O!9\l-^!9\l+B!{5P!yg%!{5~!{5zM1!$Vi&LwQ7!'7l&!9\lKLAp+01C!#r^2;_!-nV\1E!-nV6!x7%BO1O1SM3f2O3SM4O!-n]@M!9&k+!sK,!9[n6!#Vo0!$G?$2Q7lQM!-Fi+!9Z<-!}$$!-nrSL!yh$!9`83;`!-ng&M!vMR!9_G09vf3O3SM6!-i%AM!9Y]J!v41!9^|&!9^t'!9X:C!$H^@!#Vb$M4!#VL7B!wS1!#VT%!+x[6!-m0A!w:%!,na%M!zMXH!zM=E!zM%7f5O3SM8!w?C8!w?XE!zM-!86d+!9WiS!v$%!,p812!z<,!td&!-mwI!9[@0:@f6O3SM!-Zy2!-mm2M9!ux5!9W<7!ux1!9[1&!9[%'!9VZ;!9VU$!u_%!z1<9!z18F!t=1!z1&!+yz6!-lZ8L!3Lk,!s=+4!v~3!1ZyPK!z9=H!z9%:f8O3SM;O!-ll@M;!z96v!w?DH!z9-!-^K+!9V#B!v$%!,p{15Q;`!-mIW:M!-m?-:Nf9O3SM<O!-m?@M<!ug6}!ugD!9Y6&!9Y-'!9U43Mp!3QW'!#dgA:T!9U$;!7Tj'1!7Tj,1!+{w6!vz1U!vz&!%DN17Q;`!1X}]O!-l93!y|+L!y|%=f<O3SM>O!-lH@M>!w;5!9T47!w;1L!y|-=!y|,!9Sf/!-lzJ:Z!-lp-:[f=O3SM?O!-lp@!sG$!u/3=!u/DM!yD'!9V5&!9R'1!9Q~$!w%%!yBBb!9Qw;N!t=+N!yB-N!yB6!1V{PS!-kg3!xd+P!xd%@f@O3SMAO!-kv@MA!v[5!9Py7!v[1P!xd-@!xd,!9PJO:i!-lF-:jfAO3SMBO!-lF@MB!u#6u!u#D!9Rz&!9Rr'!9OD/!1w{$!vw%!xZBr!9O5;R!t;+R!xZ-R!xZ6!v:EDR!-k3-:y!-k3K:{!1TaL!vA2!1{},:!/1=&3Q!9Mz2!-ke9:}!1T<L!tF2!9On&!9Of'!9Lu,!1sY$p+01W!w_B;4!9Lf;V!t9+V!w_-V!w_7!u&%!-j\8;:!1RTL!uY2X!vy,;!#:z+!9Kc0!9KY7!sm1!1qt&!9Lv'!9Jn'!1n/$p+01[!vFCB!9J_;Z!t7+Z!vF-Z!vF=F!u$D[!uo-!9tA+;HQ!9Im:]!#4l$C!$#?+]!$#?8]!te'!u9$b!s9&!sC02SMDO3SME!1P=0MD!$%@$M!3pD$MF!&xE%MCQMD!1P5;M!'$q%!u0&;O!u6$!sO%!9Hp8_!9Hp=^O!9@C,^O!6;gl!$Cy$2iQCq!#oV;k!12oBU!$ckj!#qK,!8`x$Q1!&f,3!8_7%!t?%SMG!#xGB!7\t/!-$J%!$YH~!$YHr!$$M/!yN-?q!yw'!94saG!ym&!:<x/!1MV,1Rfi!1M7$MHQ!$lf2p!9Hy'!%SX&M!8[S,~!s^&JQ!s<-p+01a!$m\$MIp+01\QMJfy!$m<&MHfX!9312!$'S$!v%$E1Q!1NY,!tj%rO2SM!5n-8!tj2L!tj0!s^$MQML!tj3rO2QMLp+01ZQMMfy!$n<&MKfX!-[f2!$,?%MN!tm%6QE7!$nfa;TQ;VQ;WQ!9QS^!9PyC;tQ!9,0,!8aa/fpp+01o!$mM~!$mMq!#~iv!$s+3p!8vJ+uQ1|Q!9N9/!#698n!%XkMn!#5/-!#~xPMGQ!1B9Z!1`n%!s2'!uZ%!9&2~!9&2~!9&20LQ;_!1B34;|!1@'A!#>^'`!#>^'!22;+!-Q5$!1?L6!#gE4!#g<5;`!-LO&!-L;@!tN$a!tN+!3Q$$M!18f$!-K~&!#eU/dp+01cp+01b!$=9Bc!s{-1!#An+a!#An8!4<;+MO!$?G;!tx2!#D8%!sa+!#D8-!1<H7;`!1<H4<2!1;mA;a!wX+7Q!1;H6!t85P!9N3+!#kZ,!-JV2!-O?7!wX$d!u^+d!y$07Q!1:C4!w_&hp+0!vC%f!w_Ke!w_1e!w_9!21M&!#FO,e!sC2!wu;!sN2!wu&e!wu6!#c~2;`!19L4<2!18tA;b!vG/!18+3Q1!18&>!%\#0!w:1!17I1!w8&lp+01kp+01j!w8Ki!w81i!w89i!w85i!sC2!w8;!sN2!w8&i!w86!-L_1!96E&<7Q!15]2!sN-AQ!94:&<7Q!14_0!v3%!&RA%p+01n!v3Km!v31m!v39m!v35m!sC2!v3;!sN2!v3&!-[t7!u]%DQ!92c,!12h0!-J@cX!tM%20O1Q<:!-Iv0\!&#k$MP!#E92!#O%121!#A|'1O1O2SM!#h$%!#EU&!62I'!sb,<:O2O1SMSQMR!'P|%MSO2QMP!-Im8!-HB%M!&%G3_p!1nR3M!&%=+fz!s^&VQM!&%S0P!s?&W!s?222!-I;$MUp+01lQMWp+01K!-I;&MVfi!-HC2!#Hu,MTfC!-I8,!-HR&!#C-^DzQD{QD|Q!1xZ^!1x$C<iQ<l!1x$3!8ijE!sN$g!s0+_!s0&p!1Km&;p!/uz&@p!8ij~!8ij~!8ij{!xJ~!xJ/tQ<w!xJ4bp!1}L;!$2S,!xT7p!$2W%20!xO%!x<E!8am~!8am~!8am5Y!#C726M!s:&!#C74!-0}3MQ!#4_,!#86$!-0}T!-++%!-'pK!w}$!9?J1!tU&!s2$SMX!tX'!-0f5!1^MA!#<16!s}$!#<1+!1^+'!#<10!1^2+Q<<!#;s/MX!#;N2!-//:\!wS4\!s:&!v:C<!#gB&!--VA!-%k11!-%k3!--VB!wD$5!uk+5!wD-5!xs-!8^Z/!1Z~@!w986!w916!w99!5uv+<@!#@-:!9AA2!t{&6!#@-5!vN1DQ<2f_!#GM26\!s:&!#GM4!-,;0<C!v%'!8]HQ!9>{1!t~&9!v{/!8]$+!1Wm@!vy8:!vy1:!vy9!4JR+!#D?&2:!sC2!w7;!sN2!u7&:!w76!%$`1<x!-&{6<{!-&>,!1T_A!ug8>!ug1>!ug9>!ug5>!sC2!ug;!sN2!ug&!/_N<7EQ=0!-$],!1QK%!8Y~$B!<p?$!u@/!8gI7!u41!#}f&2Q=4O2SMYO3SMZ!t|%=7O2SM[!'w,4C!'w,%B!{K0p!#VD$F!s@,SM\!{h+=!8fw+SM]!#EP$!t#%!sK,p+01L!$-u$!sh+^QM]!'w,'M^!sv+mQ;`!sv+_QM]f!6\/&M_!sK+NQ!8hP+M]!,}Z-Q=Nf]!'v^K!<J7$SM`fiQ1PQMZO1O:SMaeQ!s&'!spE!sc+[O!8WV96O!,{_K!yU$!$A/'!1Us$SM!9I<&!$%&%SMc!,{SE=7O3O1SMd!8WQ5MdO3SMeeQ!s&'!s@+!&NB5M[O1SMf!,rX6MY!#vB$=!t8$gO2SMhQ!8W'1!<M[/!8W'9B!'xO%Mi!#5$$!#u}$!vi&!,q;;Mb!sT-YSM!-ot,m!#OA%kQ!s<,!wX-5!ve%lQMj!#N[&lO2QMk!,q;7Mg!8V3+!<O9m!1Sw$SMmQ2iQ!7\K%|QK!6Q#2Mn!#hO42!<Np6Mo!#hR:!'pb%!%Vd0M!44Fh2!<Nm92!<Nm0Mq!#wwO!<MA$2!<MA~!<MAsSMr!|r,!8Um8AO1Q!|5%s!zy%SMteQMte!s]8M!,sa+gQMZO1SMu!8Um&3Q!#7y$v!tA;g!}n&!$zU'!}J&b!}k$SMx!,sCAb!#487y!|~,fB!,rh41ZQ=4!uN%zeQMze!sA0Mx!uD&b!uD&{!&r^%!uD+|!ss21b!u<&}!u:0i!u:&~!,rYJ!1e<'!#32&N0!#32-={O2SN1Q!s<-!#:Q$!s?%2!s?3a!s?&3!s?22C!&X+$N0p+02:QN3p!+3]$!&X/$N2fz!,p~2!#y]%N4O2O6QN1fT!'yt,!,q8F!uV%!$<m'SN5eQN5e!sR8M~!yg+i!wI%N6!'z3%!wI'N7!t6<!wQ%N8!yg2l!wS%N9!,pGB!wK$!wI-:!wI/>AO2SN;Q!s<-!wI%!s?%<!s?3a!s?&=!s?22C!&Z;$N!9b+%N!+8$%!&Z>%N<fz!,nl2!wI'!'yi$N;fT!'z/,!,n~>!uL%!6h=%SN?eQN?e!sH0N9!w5&l!w5&@!'z<%!w5+A!sz4!w,&B!w'0o!w'&C!,n?B!w'3D!w'0UO2SNEQ!s<-!w'&!s?$F!s?3a!s?&G!s?22C!&\@$NDp+028QNG!w'&!&\C$NFfz!,ld2!w''H!w'%EfT!'z8,!,lv>!uL%!w'+IeQN!6t''!sH%N!,qv%1o!w'&J!'zE%!w'+K!sz4!w'&L!w',!,lK72E!&]A0NM!vm0hO2SNNQ!s<-!vm&!s?$O!s?3a!s?&P!s?22!6k`$QNMp+027QNP!vm&!&^4$NOfz!,jp2!vm'Q!vm%NfT!'zt,!,k&@2!6n#&SNReQ!s&/!u}&x!u}8!&^\-NS!u}0wO2SNTQNS!u}3!s?$U!s?3a!s?&V!s?22!6ln$QNSp+026QNV!u}&!&_O$NUfz!,iO2!u}'W!u}%TfT!'{Z,!,ia@2!6o5&SNXeQ!s&/!}%%MxQ!8Joy!'^$$!'{_1N!#A|9O!#C@1!$,f72P!$,fL!0TF%!$,fW!u#/!7Pv92!7Pv/!$-=G?EQ!8@73]!t++o!s5&!&8t$NY!s8/!#l&B!sK$!sv'p!'2s%!921$Np+02Q!#fY~!#fY~!#fY6Q1!&=y&=4!vZ%=!+_H'NZeQNZ!&Sw,M!%70%Mx!&`y'M{Q!#B^$!sJ+!>tA%M}!'u\1MhQ!'u\,McQ!8@24!$qZ$N!=%'+!2%/'!#WN1!$l='QMyO2SN\O3SN]O1SN^!'vK1MxQ!,]B1N\!#Q4$N!'Go$N_QMc!8@29!#Q;%!sd%MiQMcQMyO!8@2fMmQMnQMoQ!#Mf^!#M4C?VQ?Xf0Q!{f1!86%E]!{s1g!{s,2J!{s+O!{s&!86%~!86%~!86%E5Q=7Q=4O4eQMgQMr!'r{'Ms!s@'SN`eQN`!&_w&MhQ=7QMx!sY$!|&&MuQMv!sa,wQMfQM}!'s^+N!'x8$!'s^5N!$PZ%O!'`F0NC!sW&!#6Y%l!{;$SNa!}1%Na!'s^31!sT/!{A&!#6%%!s5'!#76/!-rr&2SNbeQN!82#-N9!t4&9!sX&N!#~#%eQNJQNKO6QN@Q!#Ey$!sZ+B!sZ&B!sZ'!$q=%!uy+C!'s[%0!tw-o!tw1!s5'!&bE&NceQNc!th/!,PN%NC!'sF'!t`'!sJ,L!sJ&L!'sj1M~!'sj$1!6u5-!#M<+!s8$!s5'!&bt&NdeQNd!#5w-~!sP%M~!&bp'N6Q!#M4$!tP+!;e`%N8!'sj1MhQ!85$1!#^C&tQ1zQMi!xt+!#4$~!#4$ifQ?g!#4$3!#<hG!#3s&!8,H%!#3v+Q!+Uq~!+Uq~!+Uq6!#3V'!xK&sO2SNeeQNe!&dc&MhO2e!#3B'!s:&w!#<>21!'lO%N^O!'lO5!#;D$!sJ$QN_f!8,H=!z%-fQMiQMy!sR1!z1~!z1k!'lQ2!#:c=A!'lV~!'lVp!y?0fQMs!#C/%NO2SNfeQNf!%6D&Mh!#C#%N!#Bw-!yW/fQMw!#C#%!&fS&012g!s+$h!&L|G!,;,~!,;,3!sL$!?Hi$o!tFH!,6ni!s+$r!'g@G!7~k0!7~f$p+01^!%+r<E!$@M7!$ge1!$@M%!$h6'O!#xK%SNgeQNg!'km~!'km~!'km~12~QLk!#q&$!5c=$!$iLi!5Td$Nh!$Z\2J!#R&,Kw!#q61Ni!$Z_5L!#q65Nj!#Sz/?!?K]2Nk!#62\@s!#pMN1[!#RM$OO!$iF~!$iFtLfQ?{QL!&NI`NhQNiQNjQ!w6~kQ@0Q!7v83!#Q=%l!#Fb'!;AB$}O2SNm!s8/!#AtA!sK%!sy'!4D>$Jp!%39&O!$?6~!$?6~!$?672!&i/'!%sO$p+!5mt8!$-}-LjQLgO3SNn!#7#-LlQLs!#6b0eQ1_QNn!,1j'!s_&O6Q1g!s>%!#vL$!s>,!tYJLi!#8D&gQLiO!%~c$!$Te3!'fF&Lg!'fF'Lg!{B~!{Bl;Q@>f0QNlQ!zv1b!{$O!zv~!zv~!zvJ!#Ok&!7kb'!&%e$!~X$!#:R%!']V7L!+F{%Lh!,0R:!zA&!&-q:L`!#?#+oeQ!s&-pB!']\7!=gx'L\!&,];6\!&,]7LaQ!5yM&SNp!&,H,!s3$!']H'!|<%!7k~$@!|C+Ld!']H4A!']H%@!$A;0^!$8k$!s=3!7k~&!s=%fM!7k~%|!%:<KB!$7D$Nq!sl%1P!wk$:SNreQ!s&'!srE!se,QLdO!7k{/!7kC5L!$6Y%SNseQ!s&'!sT<=V!sz$SNt!']83^!$40$Nu!#qD-@H!#q:+v!#pc/!;\_$QNvfxQNufY!'\w&!,,m&!&$?/!,#%2!5}2'3SNweQ!s&'!sS9!u$&x!#~E-!u$&5rO2SNy!u$0N!u$,!9?u0!&kI$QNzfyQNyfY!$|;&!7kR&!$|$%!vZ&!,#/%!&2P$O3SN{eQ!s&'!sI1!tn&|!tl4!$':$}!tl0T!tl,~!tl2!$'P$~fwQN}fY!$'J&!+}g&!$'7%!tI&!+|i1!vn-O0eQ!s&'!sS9!t~%!sW'!u$0>AO!$fP$!u$-Z!u$+O!3P%0A!$%/$O3fvQO2fY!$%%&!+{Y&N!+{Y11ZQ1l!vn+O4eQ!s&'!sI1!tn&5!tl5UO2SO6!tl0!+ts+O7!tl3UO2QO7fuQO6fY!#~j&!+yK&!#~W%!tI&!+xW%!tl,8eQ!s&'!sI1!tl&9!tl5hO2SO!=\K/@g!tl,;!tl3hO2QO;ftQO:fY!#|i&!+x-&!#|V%!tI&fQ@eO3SO<eQ!s&/!tK/wO2SO=!tK0m!tK,>!tK3wO2QO>fsQO=fY!#{7&!+w:&!#z|%!tK&lQ@kO3SO?eQ!s&/!#zGj!<c>/!#xdS!;mX&!'[:3!%C[%!#xdM!'YH0!#L?%LO!7h&~!7h&{!#>[,!&AU%!#w=$O@eQ!s&'!#g|+|!sQ%N|!#vu'!#Da~!#Dah1!%sn,!'X&2!7g|E9!'<_B!7hF,!7g]e!=/-%fQ9=!'WY'!7g&T!;i_/!#zv'fkfL!7g&~!7g&y!zU$Lc!zk'4SOAeQ!s&/!sO%NxQNtQN|O4!7ej0l!{I-!s2$QAg!{I%BeQ!s&'!sU+O!-DA%O!-DA&O9!#ML$!7el0!7%4%Q6>O2SOCeQ!s&'!so,!#tp%O9!'VI'l!#rS-!td't!s2&!#rM&ODeQ!s&'!ss,!sQ&!sM+!}/~!}/l!'V=0!zQ$zp+01HO!7fO~!7fOx!wt%SOEeQ!s&'!sA%Nx!wS~!wSn!'V-3!wV$!w`'f~!'/W~!'/Wr!&,X%!|D%!#:`'NO2SOFeQ!s&'!sM%Nx!#:T%!'Uw4!#R,B^!#R,'OGeQ!s&-!#R,8!'VX<H!+\U2!6YDDLYQ5!&[@0v!&X65!6YP+OH!&X3+v!sC2O2SO!+Ec,O!+Ec%O!+Ec+O!+Ec;!6[=IOHO1SOJQ1b!s1&!&rN2!tn+OKQO!&rN+O!&rN,O!&rN%OL!tfEp!'Bw5!#m>>!'BK~!'BK\!'Ak+p!'Ad'!y\=!@>x%!+c31!sg/8!sg$1!sf$12S!sf%12m11122f=!7p3$!']p$M2r!7l2$MQ2NfXfWfV!xQ=;Q!&iJ1U!zJ&!>KW$!3Nk'SOMO1SON!xu$!s1$!&rF2O!&rF&OOQO!&rF+O!&rF,O!&rF%O!&rF+O!&rF1!t],!&m>$!$C6$!tr0T!tu0A!tu2Q!'LJ+OQ!6P|+2SORO1SOS!u7$!s1$T!t#/2:!'L>2OR!uF'TQOS!uF'!tE$!'L>$O!tj%!~&0TQOU!tA$SOV!'L8+O!%eZ$!s-$!v7,W!v7-!:s_$!s-$!v7'!&lU01QO!6bd2!x#;:!v02XO1SOY!tV$!s1$!3No2OX!u_'ZQOY!tn,!?Qi,O[!tn&[!tn,!4dI1!tk1!s41!#3z/!zO<YQ1AfUO!#i>+i3N4Hfr!-=V$N!{y%!}V+0!}V9i3O2R!sX%O!}\Ci3P4HfoL!|;$!#:8$i!}%-P!#38>212Vi3Q3Hwb!se$Q!s_%i3R2Bo!se$Ri3S2B!#37$Si3T2Bb!s2$Ti3U2Bh!s2$Ui3V4Hle!-8O$Vi3W4Hopd!s4$Wi3X5Hdist!s5$Xi3Y3Hop!s3$Yi3Z3Hg!+n3$Zi3[3Hg3!s3$[i3\3H1!'Qc$\i3]3H!23b%]i3^3H1!sM%^i3_3H1!sg%_i3`3H!-?T%`i3a3H!#L:$3ai3b2H!s2%bi3c2HM!s2$ci3d2HK!s2$di3e1F!s1$!#<+$1i3f4regs!s:$fi3g5regs!wg$3go").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac binv_close Hf K2 K10 K12 K15 K16 X13 X14 X11 X17 X3 X4 :=
  unfold BINV; cbn [f_in f_out f_hold f_bits f_ob fset_op];
  split; [rewrite (Hf 2%bv eq_refl); exact K2|]; split; [rewrite (Hf 10%bv eq_refl); exact K10|]; split; [rewrite (Hf 12%bv eq_refl); exact K12|];
  split; [rewrite (Hf 15%bv eq_refl); exact K15|]; split; [rewrite (Hf 16%bv eq_refl); exact K16|];
  split; [rewrite (Hf 13%bv eq_refl); exact X13|]; split; [rewrite (Hf 14%bv eq_refl); exact X14|];
  split; [rewrite (Hf 11%bv eq_refl); exact X11|]; split; [rewrite (Hf 17%bv eq_refl); exact X17|];
  split; [rewrite (Hf 3%bv eq_refl); exact X3|]; split; [rewrite (Hf 4%bv eq_refl); exact X4|].

(*     (         , LET-CHAIN ZETA BLOW-UP): `cbn [dodist]` zeta-expands dodist's let chain, and the goal of dodist_sim
   grew to about 8,000 lines (      p11): typing it once costs 0.3-0.8 s u, and every goal-changing step paid that
   several times (destruct 3.1 s, set 2.4 s, Qed 7.6 s). dodist_S_staged is dodist's S-case body word for word, with
   two stages kept NAMED: the pull stage (dd_pull) and the window stage (wplace above, the same body). Proved by
   reflexivity; dodist_sim rewrites with it instead of cbn [dodist] *)
Definition dd_pull (x : ffx) (op : Z) (f : ffs) : ffs :=
  if f_bits f <? op then let f := fpull x f in if f_bits f <? op then fpull x f else f else f.

(* the reflexivity below under Local Strategy opaque on the record-update / copy functions: without it conversion
   unfolds them and re-compares every stage (2.1 s u reflexivity + 2.0 s Qed,       p12; with it 0.07 s each); the
   strategy is set back right after the lemma *)
Local Strategy opaque [fset_dist fdrop fset_op fset_from fset_len fpull copy_op copy_while3 copy_tail copy_do3].
Lemma dodist_S_staged : forall k x s here f, dodist (Datatypes.S k) x s here f =
  (let f := fdrop f (code_bits here) in
   let op := code_op here in
   if negb (Z.land op 16 =? 0) then
     let f := fset_dist f (code_val here) in
     let op := Z.land op 15 in
     let f := dd_pull x op f in
     let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
     let f := fdrop f op in
     let op := wrap32 (f_out f - x_beg x) in
     if op <? f_dist f then
       let op := wrap32 (f_dist f - op) in
       if (x_whave x <? op) && negb (x_sane x =? 0) then
         FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
       else
       let f := wplace x (fset_op f op) in
       let f := copy_while3 x f in
       FCont (copy_tail x f)
     else
       let f := fset_from f (FOut (f_out f - f_dist f)) in
       let f := copy_do3 x f in
       FCont (copy_tail x f)
   else if Z.land op 64 =? 0 then
     let here := code_at s (is_distcode s) (code_val here + Z.land (f_hold f) (zmask op)) in
     dodist k x s here f
   else
     FBreak f BAD (Some MSG_invalid_distance_code)).
Proof. intros. reflexivity. Qed.
Local Strategy transparent [fset_dist fdrop fset_op fset_from fset_len fpull copy_op copy_while3 copy_tail copy_do3].

Lemma dodist_sim : forall k regs0 regs m f didx,
  let here := code_at s (is_distcode s) didx in
  let cb := code_bits here in
  KR regs -> MEMI (SAVED6p regs0 X) m (f_ob f) ->
  getr regs 7 = zw (DC + 4 * didx) -> getr regs 27 = zw (code_op here) ->
  getr regs 11 = zw (f_hold f / 2 ^ cb) -> getr regs 17 = zw (f_bits f - cb) ->
  getr regs 13 = zw (I0 + f_in f) -> getr regs 14 = zw (P0 + f_out f) -> getr regs 26 = zw (f_len f) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= didx < DCN -> cb <= f_bits f -> FB f -> 0 <= f_len f < 2 ^ 17 ->
  dodist_ok X s IN ON WN k here f = true ->
  SIMRES regs0 regs m (dd_pc (code_op here)) (dodist k X s here f).
Proof.
  induction k as [|k IH]; intros regs0 regs m f didx here cb HK HM H7 H27 H11 H17 H13 H14 H26 Hg3 Hg4 Hdidx Hcb HFB Hlen Hok.
  { cbn [dodist_ok] in Hok. discriminate Hok. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr. pose proof (code_val_range here) as Hval.
  assert (Hh1 : 0 <= f_hold f / 2 ^ cb < 2 ^ (f_bits f - cb)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  cbn [dodist_ok] in Hok. fold here cb in Hok.
  apply andb_prop in Hok as [_ Hok].
  (*     (         ): dodist's body with its pull / window stages named (dodist_S_staged), not cbn [dodist] *)
  rewrite (dodist_S_staged k X s here f). cbv zeta. fold here cb.
  rewrite (fdrop_eq f cb) in Hok |- *. rewrite (Z.shiftr_div_pow2 (f_hold f) cb), (wrap32_id (f_bits f - cb)) in Hok |- * by lia.
  unfold dd_pc.
  destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [H16|H16]; cbn [negb] in Hok |- *.
  - (* [comment removed for export] *)
    destruct (blk_DD1 m (code_op here) regs HK H27 ltac:(lia)) as (R1 & Hms1 & HK1 & Hfr1). unfold dd1_pc in Hms1.
    destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [H64|H64]; cbn [negb] in Hms1.
    + (* [comment removed for export] *)
      apply andb_prop in Hok as [Hop16 Hok]. apply andb_prop in Hok as [Hi Hok]. apply Z.ltb_lt in Hop16. apply Z.ltb_lt in Hi.
      cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hi, Hok |- *.
      set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
      rewrite (land_zmask hold1 (code_op here)) in Hi, Hok |- * by lia.
      set (didx' := code_val here + hold1 mod 2 ^ code_op here) in *.
      pose proof (Z.mod_pos_bound hold1 (2 ^ code_op here) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
      set (f1 := mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f)) in *.
      assert (Hcb' : code_bits (code_at s (is_distcode s) didx') <= bits1).
      { destruct k as [|k'']; cbn [dodist_ok] in Hok; [discriminate Hok|]. apply andb_prop in Hok as [Hc _]. apply Z.leb_le in Hc. exact Hc. }
      destruct (blk_DL2 C (SAVED6p regs0 X) m (f_ob f) didx hold1 bits1 R1 HK1 HM Hdidx
                  ltac:(rewrite (Hfr1 7%bv eq_refl); exact H7) ltac:(rewrite (Hfr1 27%bv eq_refl); exact H27)
                  ltac:(rewrite (Hfr1 11%bv eq_refl); exact H11) ltac:(rewrite (Hfr1 17%bv eq_refl); exact H17)
                  ltac:(lia) ltac:(exact Hh1) Hop16 ltac:(exact Hi) ltac:(exact Hcb'))
        as (R2 & Hms2 & HK2 & B7 & B27 & B11 & B17 & Hfr2 & Bh2 & Bb2).
      eapply SIMRES_steps; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (IH regs0 R2 m f1 didx'); cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
      all: try assumption.
      * rewrite (Hfr2 13%bv eq_refl), (Hfr1 13%bv eq_refl). exact H13.
      * rewrite (Hfr2 14%bv eq_refl), (Hfr1 14%bv eq_refl). exact H14.
      * rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl). exact H26.
      * rewrite (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl). exact Hg3.
      * rewrite (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl). exact Hg4.
      * lia.
      * unfold FB. subst f1. cbn [f_hold f_bits f_in f_out]. lia.
    + (* [comment removed for export] *)
      destruct (blk_BADD C (SAVED6p regs0 X) m (f_ob f) R1 HK1 HM) as (R2 & Hms2 & Hfr2).
      cbn [SIMRES]. exists R2. eexists. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      pose proof HK1 as HKc. destruct HKc as (K2 & K10 & K12 & K15 & K16 & _).
      assert (X13 : getr R1 13 = zw (I0 + f_in f)) by (rewrite (Hfr1 13%bv eq_refl); exact H13).
      assert (X14 : getr R1 14 = zw (P0 + f_out f)) by (rewrite (Hfr1 14%bv eq_refl); exact H14).
      assert (X11 : getr R1 11 = zw (f_hold f / 2 ^ cb)) by (rewrite (Hfr1 11%bv eq_refl); exact H11).
      assert (X17 : getr R1 17 = zw (f_bits f - cb)) by (rewrite (Hfr1 17%bv eq_refl); exact H17).
      assert (X3 : getr R1 3 = getr regs0 3) by (rewrite (Hfr1 3%bv eq_refl); exact Hg3).
      assert (X4 : getr R1 4 = getr regs0 4) by (rewrite (Hfr1 4%bv eq_refl); exact Hg4).
      binv_close Hfr2 K2 K10 K12 K15 K16 X13 X14 X11 X17 X3 X4.
      split; [unfold FB; cbn [f_hold f_bits f_in f_out]; lia|].
      exists m. split; [exact HM|]. reflexivity.
  - (* [comment removed for export] *)
    set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
    unfold fset_dist in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
    set (e := Z.land (code_op here) 15) in *.
    assert (He : e = code_op here mod 2 ^ 4) by (subst e; change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
    assert (He16 : 0 <= e < 16) by (rewrite He; apply Z.mod_pos_bound; lia).
    apply andb_prop in Hok as [Hpl Hok].
    assert (Hin1 : bits1 < e -> f_in f + 1 <= IN) by (intros Hc; replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; lia); apply andb_prop in Hpl as [H _]; apply Z.leb_le in H; lia).
    assert (Hin2 : bits1 + 8 < e -> f_in f + 2 <= IN).
    { intros Hc. replace (bits1 <? e) with true in Hpl by (symmetry; apply Z.ltb_lt; lia). apply andb_prop in Hpl as [_ H].
      replace (bits1 + 8 <? e) with true in H by (symmetry; apply Z.ltb_lt; lia). apply Z.leb_le in H. lia. }
    clear Hpl.
    pose proof Hinp_b as Hinb.
    set (f2 := mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (code_val here) (f_op f) (f_from f) (f_ob f)) in *.
    destruct (dpull_eq X f2 e ltac:(subst f2; cbn; lia) ltac:(subst f2; cbn; lia) He16
                ltac:(subst f2; cbn; intros Hc; apply Hinb; lia) ltac:(subst f2; cbn; intros Hc; apply Hinb; lia)) as [Epull Bpull].
    subst f2. cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob x_input ffx_of] in Epull, Bpull.
    (*     (         ): the goal holds the pull stage named (dd_pull, dodist_S_staged), Hok the inline form: Epull's
       right side for both, its left side as the stage (a conversion check) *)
    lazymatch type of Epull with _ = ?RP =>
      assert (EpullG : dd_pull X e (mkF (f_in f) (f_out f) hold1 bits1 (f_len f) (code_val here) (f_op f) (f_from f) (f_ob f)) = RP)
        by exact Epull end.
    rewrite Epull in Hok. rewrite EpullG. clear Epull EpullG.
    destruct (dpull (ic_input c) (f_in f) hold1 bits1 e) as [[fin' hold'] bits'] eqn:Hdp.
    cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob] in Hok |- *.
    pose proof (dpull_cases _ _ _ _ _ _ _ _ Hdp) as Hdc.
    assert (Bb' : 0 <= bits' < 64) by lia. assert (Bi' : 0 <= fin' <= IN) by lia.
    rewrite (fdrop_eq _ e) in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
    apply andb_prop in Hok as [Heb Hok]. apply Z.leb_le in Heb.
    pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0. pose proof (Z.mod_pos_bound hold' (2 ^ e) Hpe0) as Hme.
    pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
    rewrite (land_wrap32_zmask hold' e) in Hok |- * by lia.
    rewrite (wrap32_id (code_val here + hold' mod 2 ^ e)) in Hok |- * by lia.
    rewrite (Z.shiftr_div_pow2 hold' e) in Hok |- * by lia.
    rewrite (wrap32_id (bits' - e)) in Hok |- * by lia.
    rewrite (wrap32_id (f_out f - x_beg X)) in Hok |- * by lia.
    set (dist := code_val here + hold' mod 2 ^ e) in *. set (opd := f_out f - x_beg X) in *.
    apply andb_prop in Hok as [Hd1 Hok]. apply andb_prop in Hd1 as [Hd1 HfoN]. apply andb_prop in Hd1 as [Hd1 Hl3].
    apply Z.leb_le in Hd1. apply Z.leb_le in Hl3. apply Z.leb_le in HfoN.
    assert (Hh5 : 0 <= hold' / 2 ^ e < 2 ^ (bits' - e)).
    { split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]. }
    (* [comment removed for export] *)
    pose proof (blk_DX C (SAVED6p regs0 X) m (f_ob f) didx hold1 bits1 (f_in f) regs HK HM Hdidx H7 H27 H11 H17 H13 ltac:(lia) Hh1 Bi
                ltac:(intros Hc; apply Hin1; rewrite He; exact Hc) ltac:(intros Hc; apply Hin2; rewrite He; exact Hc)) as HDX.
    change (code_op (code_at s (is_distcode s) didx) mod 2 ^ 4) with (code_op here mod 2 ^ 4) in HDX.
    rewrite <- He, Hdp in HDX.
    destruct HDX as (R1 & Hms1 & HK1 & A1 & A25 & A11 & A27 & A13 & Hfr1 & _ & _ & _ & _ & Hd17).
    change (code_at s (is_distcode s) didx) with here in A27, Hd17.
    replace (hold' mod 2 ^ e + code_val here) with dist in A27, Hd17 by lia.
    destruct (blk_DOP C m e bits' dist (f_out f) R1 HK1 A1 A25 A27 ltac:(rewrite (Hfr1 14%bv eq_refl); exact H14)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HK2 & B17 & Hfr2 & Hopd).
    fold opd in Hms2.
    set (f5 := mkF fin' (f_out f) (hold' / 2 ^ e) (bits' - e) (f_len f) dist (f_op f) (f_from f) (f_ob f)) in *.
    assert (B13 : getr R2 13 = zw (I0 + fin')) by (rewrite (Hfr2 13%bv eq_refl); exact A13).
    assert (B14 : getr R2 14 = zw (P0 + f_out f)) by (rewrite (Hfr2 14%bv eq_refl), (Hfr1 14%bv eq_refl); exact H14).
    assert (B26 : getr R2 26 = zw (f_len f)) by (rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact H26).
    assert (B27 : getr R2 27 = zw dist) by (rewrite (Hfr2 27%bv eq_refl); exact A27).
    assert (B11 : getr R2 11 = zw (hold' / 2 ^ e)) by (rewrite (Hfr2 11%bv eq_refl); exact A11).
    assert (Bg3 : getr R2 3 = getr regs0 3) by (rewrite (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl); exact Hg3).
    assert (Bg4 : getr R2 4 = getr regs0 4) by (rewrite (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl); exact Hg4).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hpre2. clear Hms1 Hms2.
    destruct (Z.ltb_spec opd dist) as [Hwnd|Hdir].
    2:{ (* [comment removed for export] *)
      replace (dist <=? opd) with true in Hpre2 by (symmetry; apply Z.leb_le; lia).
      destruct (blk_DCh C m dist (f_out f) R2 HK2 B14 B27 ltac:(lia) ltac:(lia)) as (R3 & Hms3 & HK3 & C14 & C7 & Hfr3).
      destruct (DO3 (SAVED6p regs0 X) m f5 R3 HK3 HM ltac:(subst f5; nf; rewrite C14; f_equal; lia) ltac:(subst f5; nf; exact C7)
                  ltac:(subst f5; nf; rewrite (Hfr3 27%bv eq_refl); exact B27)
                  ltac:(subst f5; nf; rewrite (Hfr3 26%bv eq_refl); exact B26)
                  ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia))
        as (R4 & m4 & Hms4 & HK4 & HM4 & D14 & Hfr4 & E1 & E2 & E3 & E4 & E5).
      subst f5. cbn [f_in f_hold f_bits f_out f_len f_dist] in E1, E2, E3, E4, E5.
      cbn [SIMRES]. exists R4, m4. split; [eapply msteps_trans; [exact Hpre2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      unfold CINV. split; [exact HK4|]. split; [exact HM4|].
      split; [rewrite (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl); exact Bg3|]. split; [rewrite (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl); exact Bg4|].
      split; [rewrite (Hfr4 13%bv eq_refl), (Hfr3 13%bv eq_refl), B13, E1; reflexivity|]. split; [exact D14|].
      split; [rewrite (Hfr4 11%bv eq_refl), (Hfr3 11%bv eq_refl), B11, E2; reflexivity|].
      split; [rewrite (Hfr4 17%bv eq_refl), (Hfr3 17%bv eq_refl), B17, E3; reflexivity|].
      unfold FB. rewrite E1, E2, E3, E4. lia. }
    (* [comment removed for export] *)
    replace (dist <=? opd) with false in Hpre2 by (symmetry; apply Z.leb_gt; lia).
    rewrite (wrap32_id (dist - opd)) in Hok |- * by lia.
    set (opw := dist - opd) in *.
    destruct (blk_DW C (SAVED6p regs0 X) m (f_ob f) dist (f_out f) R2 HK2 HM B27 B14 ltac:(lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HK3 & C7 & Hfr3 & Hopw & Herr).
    fold opd in Hms3, C7, Hopw, Herr. fold opw in Hms3, C7, Hopw, Herr.
    destruct ((x_whave X <? opw) && negb (x_sane X =? 0)) eqn:Eerr.
    { (* [comment removed for export] *)
      destruct (blk_FAR C (SAVED6p regs0 X) m (f_ob f) R3 HK3 HM) as (R4 & Hms4 & Hfr4).
      subst f5. cbn [SIMRES]. exists R4. eexists. split; [eapply msteps_trans; [exact Hpre2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      pose proof HK3 as HKc. destruct HKc as (K2 & K10 & K12 & K15 & K16 & _).
      assert (X13 : getr R3 13 = zw (I0 + fin')) by (rewrite (Hfr3 13%bv eq_refl); exact B13).
      assert (X14 : getr R3 14 = zw (P0 + f_out f)) by (rewrite (Hfr3 14%bv eq_refl); exact B14).
      assert (X11 : getr R3 11 = zw (hold' / 2 ^ e)) by (rewrite (Hfr3 11%bv eq_refl); exact B11).
      assert (X17 : getr R3 17 = zw (bits' - e)) by (rewrite (Hfr3 17%bv eq_refl); exact B17).
      assert (X3 : getr R3 3 = getr regs0 3) by (rewrite (Hfr3 3%bv eq_refl); exact Bg3).
      assert (X4 : getr R3 4 = getr regs0 4) by (rewrite (Hfr3 4%bv eq_refl); exact Bg4).
      binv_close Hfr4 K2 K10 K12 K15 K16 X13 X14 X11 X17 X3 X4.
      split; [unfold FB, fset_op; cbn [f_hold f_bits f_in f_out]; lia|].
      exists m. split; [exact HM|]. reflexivity. }
    (* [comment removed for export] *)
    eapply SIMRES_steps; [eapply msteps_trans; [exact Hpre2 | exact Hms3]|].
    match goal with |- SIMRES _ _ _ _ ?res => change res with (FCont (copy_tail X (copy_while3 X (wplace X (fset_op f5 opw))))) end.
    apply (win_sim regs0 R3 m (fset_op f5 opw)); subst f5; cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob fset_op].
    all: first [ assumption | exact C7
               | rewrite (Hfr3 27%bv eq_refl); exact B27 | rewrite (Hfr3 26%bv eq_refl); exact B26 | rewrite (Hfr3 14%bv eq_refl); exact B14
               | rewrite (Hfr3 13%bv eq_refl); exact B13 | rewrite (Hfr3 11%bv eq_refl); exact B11 | rewrite (Hfr3 17%bv eq_refl); exact B17
               | rewrite (Hfr3 3%bv eq_refl); exact Bg3 | rewrite (Hfr3 4%bv eq_refl); exact Bg4
               | subst opw opd; lia | lia ].
Qed.

End Walk.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
