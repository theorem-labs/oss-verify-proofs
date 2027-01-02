(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_7 carried to the dsl plain image by        's pipeline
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p If6_2p If6_3p If6_4p If6_5Ip If6_6p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_7p () := KReplay.lz_vm "#$F:C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!t%[4D17b3J6P6If6_1p7KREGS6pC9!swZ3J6S:InffastCtx6ffx_ofC!uqk<!uq&State:is_lenbits!t/y;is_dist!t0$!v0_8ISLayout<codeptr_addrC;!w|_2DP2Zi4IS6P:is6_LENFIX!szl;is6_DISTFIX!x,~encode!x,~ist!t0$!{7kMEMINV!}#a2DP5DPImg5pseg!z{m6ZIface7arr_lenI!#6A<Z!#3:]!w:@9ic_outbuf!#4BlSAVED6pC!#6>v4f_ob!#7b15Logic2eq00C8!tB[PropExec4getrK!#96C!#:K=1Z!#:D-!tp-4True01C!t'@4BvWf!{d\2E1:SymEx2Expr2zw!wK|!xMy6f!~`$!t&x5f_lenC56Stdlib6ZArith6BinInt1Z3add!tF{out!wO{in!wO{hold!t&{bits!wP<2le!sB>t!x0=pow!sC=sub!xMyx_beg!#4A73and00!#30?1!#7}x8ic_input!#Fe;4bool00!#<V_;!#<V%Safe9window_ok!#:Gzs_!t1%K!uIA1!#=5wgetC!tF;9andb_prop!z<=leb!sC=eq!zYy7x_wnex!u0=4and!tI}siz!~#=3ltbC<!tHZ!#?Y07p3FXG4Walk6SIMRESK!#7nxstep!yvn!t'/9copy_tail!t,x;!t,$while3!w<vwplac!xZ=6leb_l!#JT\!tG14p7blk_DWP!t?<>pow_pos_nonn!#7C9!#Bl$0!sj<:pow!sf&!#5$x7is_bitsK!#FL:1!#7c;:comparison!u8>7!sL%e!#6/<list02I4!sg&9micromega:ZM!s1';!s|%!um$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!#IsA3!vBN1!wbB!xq=!sF%!wV76VarMap1t!tX8!sD,1!sD@!y+7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L1!y6>5PExpr!{bF3Op203K!uOA!y5=!#c+&2!uQF5!t~E!v@G3!uJI!v<F3!sIE4!t;I!uQF7!yr<8B!uQ&!sH6!}g-CZ!sT$Checker_sound!sXA=!sX0!sR6!|W&4f!{B5!#8M&x00I!#WsZ6CatSim6msteps!#Xdgmk!#TD]!#=V$D6P6Segs6p7s6p_rom!#>Ok6dwp_pc!#;P;8eqb_spec!#N+zs!#H7$!#4V;7reflect!#`Uz!tP$size!#Esxfset_from!#H#w7fromptr!#H%y7copy!#]Gz8!v9$len!#Q+r6wrap32!w7~tr02!w7y!v2$!w7^!#If7W1h!swj1p=!#v5$P_fram!#K^j1p<kregs6p_kept!#fB^9!#fB$Tac6reg_in!#XBA2C!#9;68eq_ind_r!#5n<lt!#5n$!#4g;8BoolSpec!#[qa<!#[q%Model3cp!#e^<6to_na!#`t<6of_natI!|#~r!#Mk44Znat5Z2Nat2i!#>=6;ZifyClasses;rew_iff_rev!#=u2Peano2l!#Q0>3max!t0B5mkrelI!#L^?!u::Nat2Z6inj_le!t4Eapp!sK68ZifyInst@!wS%_!wz%_eq!z%=max!z%7!#@~%or!#JrG6!{O9!w2%fl!uFB6!uF$2!sLB3inj!uj?7Inj_Z_Z!tY86!}&%!|:m7cpn_out!#ZTt7blk_J5c!#7MpJ98!swsc!uru9w3_simresC!#H3a<!#H3$_trans!$$Dj5faddr!#=3w6f_from!$,N`!vq2!zb$len!s{p6cpn_i!szq8cpn!#u-$!s|t!$4D_!s|+7If6_5Ip7srcn!#pZn!#E+%9!#E+$_i!uxvdist!#5Nl!#i$$op_cpn!#6h73not!#E8q2h!#3pt8slot0_in!#:|E7!#;b75False!$>3k!uc+mC3!$,_$7tactics<f_equal_hel!#I3r2e!vyu:w3c!#7l&!t|q3h".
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
  ltac2:(KReplay.run1z (kr_t_If6_7p ()) [] "#@_kp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1=Q1<g003LQ!ss&!sU$O1pB1000S1>g003nS1?g005IS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg006Zp,1sp,1cp,1rO3S1Ag007iS1Bp,1sO1g009JS1C!s4+:lS1Dg00<?S1Eg00=SS1Fp,1Sg00>h!sM%O4S1GQ1DQ1EQ!sC+@I!sC,Hf2O<S1Ig00AkS1Jg00C:S1Kp,3mem!u'$g00DGS1Lg00E_S1Mg00F=p,1cO1O2S1N!uK/P0g00G]S1Of4Q1AO2f2g00HnS1Pf1O1O:g00JHS1Q!v]%JbS1Rf4g00KiS1SQ!wg$LLS1TQ11!s%$!wX&UO1S1Vg00LjS1Wg00MFS1XQ15Q1VO2dO3S1YO2g00MiS1Zg00O3S1[f2!w[$3Q!t>$Q1Rf5Q!t4$Q!t/,2!t5/\O1S1]!s2%^Q1WQ!t2&^!t2$O2Q!t&$PMS1_f3!t&36!t&-2Q!sm'`!sm-`!ty&a!sp'QiS1bf4!sp37!sp1!us$cO1S1d!ss-d!ss&e!ss'SDS1f!wJ'SaS1gf5O1O2!t&18!t&-]O1S1h!sz-h!u^,Q!sr$I0g00U<S1if6!sr59!vl1!|q$jO1S1k!sz-k!vZ0VVS1lf7!uh3:!sp18O1S1mO1S1n!sp-n!sp0X2S1of8!sp3;!sp1!xG&p!sm-p!vW&qO2Q1Rf<Q1qO2!si/<!si-!~i$r!sd-r!sd&s!sd%=Q1sO2O3g00YNS1t!s[$3O1Q1[f;O1!zR$YjS1uQ1_f<!}n$ZFS1v!xJ'!tn&w!uT$S1xO2!tV$MQ1_f=O1Q1fQ1[f=!s_%cS1yQ1g!s5&[@Q1AO1S1zO2!tQ&\[S1{Q1tQ1pQ1bf>O1O2Q1u!s2&Q1xO2O2Q!sI$g00]6S1|Q1lf?!sN+!s2$Q1vQ1wQ1o!s?%!sZ,Q1|Q1of@!sU+!s2$!uA$:O1S1}!sQ2ifA!sQ%t!s2&Q1LQ1Mg00]T!#3G+~!s\%tQ1zQ1gfB!sY%Qg00_3S20g00_SQ1AQ1N!se+`fS21!#4s%2S22fCO4g00bFS23O3p,6Hwin_b!vf$!t\&f0O2S24Q1uf0Q2!uK1g00bfQ1MQ!s{'f1O3S25!u\%2!}?+2!u^$!s$$2O2!#89$i201ipB11!tx$d>S26g00daS27!x'$gfEO1Q1bfE!uN%NO2S28Q20Q!sW$e>S29g00e[!x;%2:Q1|O2S2;g00g8S2<Q27Q1[fE!xb$gV!sM&=O2!sj+i3S2>!sJ&!t8+S2?Q!tQ&yQ2=!sE&O2S2@!s2+!u~$!sL&2@!ts,22O2n010!s#$20000!t<'Q2>Q2:!sg-!tm-!sl$=Q2:O2S2A!sX/1y!sI'!sC%B!t9-<!tt-A!tt-CQ2B!tp+!tI/y!sc&!sF$S2D!u8%2:!sQ$S2E!s4$D!u::!ua%C!ua<1!ua/!v_/!uj,S2F!v_9F!v_?!t21!s401S2Gf1O3!zM$Q!tH$8Q23!#4@$20Q2G!s4$!zn&!s9%!yr'F!x`%F!yr+!s_0!s%%;!wl,FO1Q!yQ,!wa$[!sj0S2H!yL3!s>&I!s2+!uk0I!tM,!yLGF!yL1!t^$!yA6F!yA+J!t--!yA4!ti&KQ2JO!yA<!sr$JO2S2LO2Q!y6&L!y6@K!uK<!y60H!y63!t^&M!vI9M!vI?!y6?!xB$g00iPS2NfJfIfHQ1SQ1;!#4F,!#@['!s2+1!s;77O1S2OO1S2PO1S2Q!#4|%!s$$S2RO1S2S!s:1TQ1WO3S2Ug00jiS2Vg00lFS2WQ1Ag00meS2X!s1%oFS2YQ1AfG!#9&$O1O5f0!zp3H!z+%H!zpJI!zp7I!sj%I!w5%Z!zp3!s>&[!s2+!wM0[!sa+!zpHI!zp1I!zp:I!zp+\!t--!zp4!ti&]Q2\O!zp<!sr$\O2S2^O!zp+^!zp@]!uK<!zp0Z!zp3!t^&_!vI9_!vI?!zpDQ1M!#<o&!xq&f1f!t[$!sC$tf2f!tK$`!#MJ%2aQ1t!sI%S2b!s[,!sM$!s[$S2c!sR%Q2cQ1tf3f!#<u'g010_!sc%f1n20!t]'1!tz$000i211mpB0121i221n!s1$2S2d!tu&2apB1121!s+$2S2ef0!zp&K!z+%K!vI%fQ1Nf2!u7$Q!s3$O2g011?p,2fx!#ML,p,2ra!#O9-!#Ob:p,1CfMQ1[fLO1fNfKfIg012PS2gQ1wQ!#Oe&O2S2hQ1uQ1|Q1wO2S2i!#BE&!sH+!sE'v!s_3j!vE'S2k!s/'l!se'!ss$mg0138S2ng013TS2o!si/f1O3pB!vd%32Ha!vZ$3S2pQ2mQ2n!so&!t4,!vb$3S2qQ!u:&T!#4=,U!#3^$r!s,%sO2S2tQ!uC+2s!u=2!sH%u!u7,v!s/'w!tL&!tz%2s!tt,!tn'x!tn1u!tn3y!tn-9O1S2zO2S2{!t\-z!t\3!sH$|!t\,}!s/'~!t\1z!t\430!t\1|!t\231!t\%g0148S32!x++33!t_,!s=,!te0!sT/4!tk+35!s/'6!tk0!sT'!tq57!tq0!sq,!tq'8!vO'ofT!~u%!zC+ofU!zA5ofVO!#GR,!}s'!tZ-1ofW!tX5!tU0!sr+W!sr2!sO$!t^%nO2S39!t]-n!tY,x!v/,:!s/';!tS1n!v%5<!tR1x!v%3=!tI'}O2S3>!tI-}!u|3!sH$?!tT,@!s/'A!tT1}!tT5B!wW1?!tT3C!{$,2rO1S3DO2S3E!yG-D!yA3!sH$F!t\,G!s/'H!y;1D!t\5I!t\1F!t\3J!t\'C!zM,K!v8-C!#4W8!sT-L!tf,M!s/'N!vD1C!z{;O!tl1L!tl3Pf1g015VS3Qg0160g016VQ!#5X%!{2$eS3RO1S3SQ3Mf4Q!s3%TQ3Gf7!s3&UQ3@f:!s3&VQ3:f=!s3&W!{o,b!{o7c!z{/f@!s\&XQ35fC!s3&YQ2}fF!s3&ZQ2vfI!s3&[Q2kp-0!#<@&!s%3g0177S3\g017WS3]g018CS3^g018oS3_!sI%9XS3`!s1%:AS3aQ!s%7g01:`S3bO1O1S3c!s,%dO1S3eO1S3fO1S3gO1S3hO2S3iQ!t'';?S3j!s1&h!s-%<I!#X,$2S3kQ!tH$Q3fO2S3lO3S3m!sa%!s?'eO2S3n!s4'bO2S3oO3S3pO3S3qO3g01<gS3rO2S3sg01=SS3tQ3]O1O3S3ug01>3S3v!s8$g01>SS3w!sq$!s+,g01?1S3xQ1MO1f8!sA3OS3yQ1Mf6O2S3zf8Q!sP&O4S3{!s5/O4S3|!sf1Q!sa%2O2S3}!sR/!sM,!sG$3O2S3~!t&040O4O4f1Q!t~4Q!ty4!sj$8O2S41!sj12O4S43!tb87O2S44!sU15f8!sD&5O2S46!tP$8!tD@4O2S47!sm18O4!v+$49g01?mS4:!sA$g01@KS4;g01@oS4<!s;'AZS4=g01B9S4>Q4>g01BYS4?g01C9S4@Q!sQ&Q4=Q!sG$Q!sB%]S4A!wj%DHS4BQ1MQ11Q!#\+%4Cg01DkS4DQ!sA,2Q2OO1S4!#T^$4FO4g01ERS4GO7S4Hg01F2S4IQ4>O1Q4;!tG:FTS4J!sB7Q!tz9Q!tu'G8S4K!tZ$|O2S4LQ!tk212!#dZ$4MO1S4N!~w$4Q!tk%Og01G[S4P!t07f:O6S4QO7S4RQ!u6A!tr@!t\'2Q!vA'Sg01H?S4Tg01HfS4U!sL-3O2S4Vg01IIS4W!s?$FQ4CO3O3!u,+X!t]aSg01IlS4Yg01JSS4Z!s<$!vb%wO2S4[Q10Q1m!~L$4\!tE+]!tEa!t/%T!#4U&4^!wp$V!t,+_!t,a!xg2j!t3%`!t,+a!t,m2!t,$S4bO2S4c!t0+d!t0l4E!zc-e!s},J!s}YY!w,/f!sVBV!sV$!xd,gO7O8!s$1g01K6!sj,?O2S4hg01KXf0f2Q3!#PZ$3O2!#Pe$g01LJf0f2!#Pg%dg01M6!vh$|f1O3O4S4ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__p!t>%?!#>\=Q1tf4f6O2S4j!#j,+8O2S4kf9O2S4l!#n2$f7Q1ff2Q1yf8f6!#mk$S4mQ1uf8Q1xO2S4!#B<$!|@%!#8b$oQ4k!s%&1{!#A'$f8O2Q4n!#Il0!s+J127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0!#nJ%hO1!#HL%!s2&g!s,%_!s,%z!#Dj'!#R7'!#Ly'Q1[fhO1fUfWfZf[f\p,:Hdistbits0p,9Hlen!s2&6H!s/$OAi2@7__arith!xq$@i2A7__sat82!s7$Ai2B!s7&0!s7$Bi2C!s7%78!s7$Ci2D!s7&6!s7$Di2E!s7&4!s7$Ei2F!s7&!s{%Fi2G!s7&!s{%Gi2H!s7%6!s{%Hi2I!s7&!s{%Ii2J!s7&5!s7$J!s='K!s=&7!s7$K!se'L!s=&9!s7$L!t5'M!tF&1!s7$M!t]'N!s=&3!s7$N!u,'O!s=&!tA%O!s+$Di2P!s=&!tA%P!s+$Ci2Q!s=&!tA%Q!s+$Bi2R!v^&!tA%R!s+$AOCg01MUS4pQ!$&j%{g01MoS4qQ1Kg01O8S4rp,2fxfO!#dY%2T!#wk&;Q2TO2dO3Q1<efNg01P?S4sO5Q!sZ'0g01QPS4t!#^d%MO1O2fNQ4sO5O3Q16Q15O1S4u!#y&+!#]M$4vQ1RfPf0O2O3i2S1r!za$SO2i2T1R!}a$TO2Q!u/-Q!u&$!tI+PQ2UfOQ!t]1Q!tX+N!tX$O!tX'!tP+!tG%Q!tG%S4w!tE'!t@%Q2NfQfPfOQ2UQ2VQ2WQ1AQ2X!s+$YQ1AfN!#f10!tg6RQ2UfQ!tg<P!tg$Q!tg:S!tg%!td'!t+5SQ2UfR!t+11!t+,Q!t+$R!t+41Rf2!w?%xQ1RfT!t5/Q2NfUfT!t%$!uk9R!uk0!t_1UQ2UfT!t_13!t_,S!t_$T!t_75!t_%yQ1RfW!t_/g01R`g01SBS4z!#3}&|O2g01TaS4{!#~7%!sB/3S4|Q29!s:02S4}O2Q4}Q20Q4{Q4|!#j[-f1!#hz+YO1g01UDS4~!#T#'!#je-Y!#c_$YO1O2S5!#kj'yQ!sV'!sK&O2S5!s2,!#gH-5!sg,!#hm7S5!t@-!u;,!sp+!tx-Q1f!tF,!sQ'O2S53O!#k33Y!sI24!tT-!#k9,53!u7-5Q54O!#k92!ta,y!si&!sL$S56!uY%!sF+22O2S57Q27Q56!#kP>55!v0<!#kP-!w40!v63S58!w498!w4?!t81S59!sE0!#kY%!{K1\Q2Uf[!{'$S5:!s=+:Q20Q1<f2!#sl9!#sZ-!$;A'1Q!#sT&S5;O1S5<O1S5=O1S5>!#sX-O1S5?!#sZ$5@!t7%!y33Z!uX$!tJ6!t5%!#tO05A!ss&B!sX4!#um-1Q!tZ%CO1S5D!sh1E!sh&F!vo1S5G!va1!vI&O3Q2Nf^f]!v^$!#3a30Q1?f3!s-%!|w%g01VcS5Hf[g01XBS5I!|s3[!xe%J!s,%KO1S5LQ1bQ!s1%MO2Q5Hg01YaS5NQ1Ag01[>S5OQ5Kg01\\S5P!{V$MQ5LO2O1O!zl$Qg01^3S5R!{D$gQ5QO1Q1_!s-$!sL%Q5K!yL1!u+,!wV/!tl&S!uJ2_RS5TQ5Hf[Q!uH%!|~%[!t+'S5UQ!tg%1[Q5U!}j0!sF%VO1S5W!u_$!s1$X!|-%!tP3bQ5HQ!uo$Q5OQ5V!s|&5XQ5W!ue'!tQ$|!s}%!|0%!sZ0TQ5Y!#39/Z!ti'bQ5Z!u]$!s-$!v\,[Q!vW,[!vW&!uQ+Q5Y!#uG15V!vh;1[!vB/!vv4!t]%\O1S5]!t\$!s1$^!u73\!uk'^Q5]!tt,_!tt-_!tt&_!tt,\!#wK>!s41!#;P&i2U4Hms!#u^$Ui2V4Hwok!s4$Vf1!#9d+52!#3X-!#3D/5@!|8-6!#81%[O1!{Y+O2S5`!#7{,!sD%1b!v0%!#5D&J!vB+!#5[/J!sO-!#5[3S5a!$/q05`!$#F-5a!$/q7[f\!tl0!$#y5>!sL'1bf\!tt-!~#2!sA$S5b!s2+!u10b!sd-!u14!tC%2Nf`f_f^!#3`:!yh,]Q!#3N4]!yh,cO1S5d!yh$!s1$e!yh3c!yh'eQ5d!yh,f!yh-f!yh&f!yh,c!#:o2!#Dc+!vm-^!vmH!zo$bf!zn$S5g!vp9!sD&h!s2+!vp0h!sg+!vp=dQ!#}c$[fa!te-!#}Z&!s=2O2g01`o!#}d`cQ1[fb!uT%bO1fBg01b@S5i!$O'?Q1A!#QO+!#Qa+GQ1HfdfBQ3tQ4uO1S5j!#Wv$g01cWQ5!#\E$5kfa!#E]%!s@$dmS5lf0Q5j!uH$f:S5mO3S5nf?f1O1i2W2_HpB012Wi2X1k!s1$XOAf9!#E]%!$?/$3eg01fZS5o!#F\%d!$FZ&V!#;{%pO2!sA$QQ1<f0Q1ZQ1[f!#mN$5qO3i2Y1b!t'$Yf_Q1RfBQ5pO2f=Q5pO1O6Q!t$5`!t$&r!t$5b!t$%O!#Y?$Yf]!sx&r!sx%r!sx$2hQ2lQ2pQ2qQ2tQ2wQ2xQ2yQ2{Q2~Q30Q31Q33Q36Q37Q!#zq-!vh&s!#zt/k!ys$!#r'1l!sP%t!#X10S5u!#zz2m!#tW55v!#z}8m!}9%!#tc/5wQ39Q3;Q3<Q3=Q3>Q3AQ3BQ3CQ3EQ3HQ3IQ3JQ3KQ3NQ3OQ3PQ3SQ3MQ3TQ3GQ3UQ3@Q3VQ3:Q!#tP-x!uK7y!tN/S5xQ3XQ35Q3YQ2}Q3ZQ2vQ3[Q2k!#\D%!#q5%Q!#q'%!#mD&}f1!#m:,5yQ!#m+%!#b`XV!#cj0!#e~$5z!#aA&5{!#cgC_!#c2CfQ5{!#b0$Q4hQ4ipB212!#Ys$!#Wa$!#_s$!#_k$8S5|!#_=+0f!t^$}!#^T-!s8$~!#^K+2O2!$4[$3O2S60!#^T3!#^0'S61f0!#5R/~O1fLfrO!t[%@!#XK$!#Xh$!#Y,$!#YJ$!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s2-K!sD-L!sV-M!sh-N!sz-!#ZX%!s+$!#ZM%!s+$!#ZB%!s+$!#Z7%!ul+!#5W%!uq$!#5c&2=O2O2e!}VT5sQ5uQ5vQ!{sq!{G=!#dz>3\Q3]Q3^!#z\0gO2S62!s:'j!s+$kQ3nO3!sN1dO2S63Q3oO3S64O3O3Q3rO2!|Z'O3!|\+49!|GDH!{bD!#s'D!#qnD!#pqD!#o,D!#nED!#mh,g!#l@$S65!#lK&!}MG!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?S66!xO?4jQ4lQ4mQ!#ib%|f7O2S67Q!s%%1uf7!#j&$68!#i74S69!#iRpS6:!#iU'~O!#iU$S6;!s5+g!s,%_!s,%!#iXB~O1fkfmfpfq!#iVE!#3v$!#3|~!#3|j!#3X~!#3XgQ!#;v6yQ1Mf1O2S6<!~JD!#veV!#z|$pO2S6=!#zw/Q4gO7!#wic!#{p-6>!sz$!}aCS6?!tb$!$bA%f0O2!$_6$!|_%@O!$_9+!v7%AQ1uf!$bV$S6B!#AR/7S6Cf0Q1b!{<$oO!#p'$!zl~!zlkOH!#lm=C!#][%5?!#nl+5?!#nl+d!#kG2!#_#'!#HD$!#GI&2S6D!#_$;11Q!#_z36E!t?,6E!t?+S6F!#_=6!#a235;!sl%G!s,%H!t&1I!t&-I!t&-J!#W%0!uT&!#Tm%@!#MC[0O<S6K!#U9%!#J{$0!$kY,3O1!$kV,!$++&dO3S6LO2S6M!$n|'WBQ!$Uk'!$<n%O!#V\&u!w85N!t>,1!$m\02Q1\O1S6OO1S6PO1S6Q!tQ,6Q!tL&RO2S6S!#MY%d!vY%TO3!{[%!#OC'Q5lf0Q3\Q4uQ6L!s/'RQ5jO3S6UO3O2Q5mO!$nN,!$S-$6VQ1RfEf1O2O3S6W!|Z-S!#oo%!#s5%!#tO?DQ5@fe!zE?d!v3%d!#D,$!yS$6!#e9%6X!s7'I!s7&Y!#Ta0!t$&!w&%!x2DO3S6ZO2S6[!wy8d!wy7!tl1!wv3!w^$O3S6\O2S6]!wR&e!#Q'&!wO=Z!s/'\!wO&^O3S6_!wR&S6`!t:&!wL%F!wX%a!sz'!wL7Q2Nfgfffe!#[QDd!#[Q5!us%!t5$bO1S6cQ1bQ!s1%d!#[Q16b!#[Q%6dQ6c!#[Q'6e!#[Q+6eO1Q1_!s-$!#[Q%6b!#[Q<!yN6FQ5@fg!yN?f!w`%f!u'%fQ6XQ!y54g!y5:!xp:f!xp7!t61g!sh'!x['g!}/%h!x^/!x,2H!x,%i!x,9!ur5GQ5@fh!#z|2!ur/g!tb%g!vx%!uo6h!#5qh1O<S6j!|e01Q!|R%k!v`8g!v`7!t|0!#3m+Q!|D%l!vg&h!|D3!vd+1Rf3!va%mQ1RfI!#4B$!vj5Q2Nfkfjfi!{iEh!{i6h!{i,nO1S6o!{i$!s1$p!{i3n!{i'pQ6o!{i,q!{i-q!{i&q!{i,n!{i<!xo1IQ5@fj!$#42!xo/i!vq%i!xo<j!xoi4O<S6r!xo04!xo&s!xo8j!xo7j!t|%!#^o$6t!sr,5!xr&u!xr&k!|[%v!xu;6!xu%wQ1RfL!s2%x!xx8!ula5O<S6y!ul05!ul&z!ul8k!ul7k!ul%k!{]16!ui&{!ui&l!{]?7!uZ%|Q1Rf!#Is%}!uf5Q2Nfofnfm!{^El!{^6l!{^,~O1S70!{^$!s1$1!{^3~!{^&71Q70!{^+72!{^,72!{^%72!{^,~!#8I<!wk]7O<S73!wk08!wk%74!wk8n!wk7n!wk%!sB$S75!sr,9!wn%76!wn&o!zY$77!wq;:!we$78Q1RfP!s2%9!wq6!t}/9!t}&:!t}8o!t}7o!t}%o!yj1:!tz&;!tz&p!yj?;!tk%!s2$Q!s2%=!tw3Q2Nfsfrfq!yhEp!yh6p!yh+7>O1S7?Q1bQ!s1%@!yh27>!yh'@Q7?!yh,A!yh-A!yh&A!yh+7>!#s^>!u^&!v|&B!v|8q!v|7r!v|%r!u1%C!sr,=!w#&D!w#&s!x{%E!w&;>!vv%FQ1RfT!s2%G!w&4!tE+!vT$bfs!xC1>!tB&H!tB&t!xC??!t3%IQ1RfU!s2%J!t?1Q2Nfwfvfu!xAEt!xA6t!xA,KO1S7L!xA$!s1$M!xA3K!xA'MQ7!$,7+7N!xA-N!xA&N!xA,K!xA=!vD$u!vD%u!vD1@!vD&O!vD&v!vD?B!v8%PQ1RfX!s2%Q!vD1g01g8S7RQ1[fw!t?%wO!#x4$gZS7S!tZ&!sA/Q1t!s2&!s@&O2!#=;%!sL/S7TO3!s>&x!s>%!#pd$20Q!s}+y!s?%y!sW%U!t$&!s<$[!s<'VQ!$<m1!#{L6{!sR%W!s2+!$9H$7X!sU&7WQ1b!s@0Y!#{R6!$7e25@f}!$7e$7Z!#Hx,2!$7e%!#?n6}!$4r+p+01Ap+01@f~!$4x=!$#\/Hf}!zK6}!zK,[!$0g'f}!sC2O2S7\!z2-\!z2&\!sG'Q7[!z29i2Z4Hms2!y&$Z!s+$Vf1!wk&z!wk%z!xj%!wR$7X!vN/!v:06X!uy-!$#A&!wv4~!uC%]!s2-^Q22!$#[&!s3$O2Q5oQ1?Q5Tg01h>S7_!$7B$iLS7`!}q$OQ5H!w#$!vR5!s=$!uo%S7aO2S7!#O+&1b!sB&!sL/S7cO1S7dO2S7eO1S7fO1Q7eO3!$DA$7gQ1?!xA&Dp+01Cp+01B!xD65Hf0!wJ+f0!wI$f0!wi,!t_%hO5i2[1fpB012[!u^$M!vE$gQ7eO1g01ilS7iQ!u^$!ts'1S7jO1S7kO2S7lQ1M!t_JQ5TQ!vZ$!su,A!su%m!va,A!va9A!v;%nO1S7oO2S7p!vd0A!sO3q!s,%rO3S7s!vZ&t!v-%f0!zL$s!v&1O5i2\1z!v#$\!v#'_!u|$S7u!u[N!t5'!ve'rO1Q7iQ7mO1S7vO2f0!tE1!t@07c!vmX!v^$7p!$KL$!ud$!tR/!v?'7vO2S7wQ1_!vG+!tW<!x\+!t^_Q7qO2S7x!tb=!#h%$!t^AOQ7bQ7cO2Q1?p,6WLEGW1Q1O!tb$Q1AO2!tb$f0Q7mQ7nfJfBf~Q3Qg01jLS7yQ7oO2f>!uO0!yF$M!#:?+KQ6\O2Q1Z!|1$!$-5$\S7zf:f5!vX$g01kkS7{!sf-!$->Zp+01!%6N$7|!$-A-p+01JO1O!$'w2p+01!%3[$7}!$-G17!%,d0!sR%L!$-J580!$-J7!sU&O2S81!$-P182!$-Pvp+01W!uZ:X!xk%!uQ&83!#q[N!#qQE!$,7+6>!#ogC84!y5$!$+\+0O2Q6A!v@-7S85f0!x}&]O1p+01Q!#oD~!#oDq2!$7:-`!#f1&d!#e,$86O2S87!sD$Q!$7=+!%[|$!}t&B!}f&!$7J%S88!sv+p+01CQ86O2Q88fzQ87f[Q86O1O6Q1RfJ!sA$S89f9Q86!$k{%5lQ86Q6_O2O2S8:!tn$!}U%89!tK5!#33%S8;O3e!}},JQ1eO2S8<!sX1Q7xO1S8=!t~%eg01lIS8>g01m4S8?Q3aQ3bO1Q7m!#E+%!xc%g01mNS8@!$/N$!tE+S8AO2g01mkS8Bg01nPS8CQ1MQ8?Q7iQ1tg01noS8D!s~+!#j$&3!%ZP$!$t7'8EQ7mQ8Ag01oQS8F!sk$!sq$1MQ7`Q1Mf0i2]1x!w%$]!t+$MQ!t_$f0!#hN%]S8Gg0206S8H!#53-!s0+!tC&!u6,O<S8IO<g020cS8J!uT4Kg021ES8L!#M?&!sF0!w3$MQ8A!s;-!$H7&t!tO/|!sR0|O3!xH%!u6&!sP&!y[$S8NQ1M!#6N_!#5v$8O!#6N2L!#3r9M!sV%P!#6N18Q!#6N5N!#6N6R!#6N;N!#4u-!#6K&S!#6KzY!uW:Z!#6K0T!$5Z=!$048!$5W16!$58'mQ3o!$5$>!%-^<6!s<046f6!%/g,!s2-!s4%!sg/}!s7,z!sP/S8U!sS/~!sB1V!%0@0!tT3!s6247!sd1WO4S8XO4O4!#9QAg021_S8Y!$+@l!$|#$S!$+5'!$AqBT!sS,S8ZO7!tDYSQ4DQ4L!tD+!%,q88O6S8[O7!$,p-;!uqp!$D7-1Q4MO1S8!#PI$!uY']!tk;9O6S8^O7S8!%'Ya!%+P$!wH,!$;a~!$;a4_!$;a%8`!$;_i?i2^4__p!#9%$^S8a!~V<!#8E,f4!#7i&f0f4O3S8b!#87&f4Q1|O2!$~|$!#8J&|f6O2S8cf8!#<5/!s<%dQ8c!s%'d!#6s-!s+>!$<7H?!s+$^S8e!$<1&p+01_O!$<4%8f!u:&L!$px$8g!sH/[!s0+!$<@;fLfMp+01Np+01S!$<?E>!wd$@i2_!$zs%!${w$_!#B^,Q!#C&,!#C<$!#CN$!#C`$!#Cr$!#D+$!#D8~B!#E|'_i2`3z!$~t%`i2a3H!s3&aO4Q8>Q1uQ7vQ!%s~$uQ8A!s1%8B!yO'u!y<$!#@6%!s4$Q1Mg022CS8hQ1u!$|#%8iO1i2b1y!sP$b!#@P&jQ7vQ8AQ8F!#A6+1MQ7i!#A%$!t#,!s1,8C!#@h%7i!#W}$!sr'k!#B2$Q8IO<S8lQ1xQ1x!#A<&xO2S8mO<Q8KQ8MQ!#?_X8OQ8QQ8RQ!#=mp!#=;B!}i<!#=D5!$Kj'lQ6!}p$n!#=G3S8o!#=JE7!#=J27!#;j-p!s5/O4!sT23}!s7+44!s_1qO4S8r!sV,~!sE1s!#=P77!tj@3zf4!#?6,!tg0!#=\EQ!#=WP8^Q!#<X?Q!#=LG!#<[&S8tO7S8u!#9aE!#=YBY!%?0+2P!#Fd$v!#:eJ!ua:!#<];;O6S8wO7S8x!#>KZ!t#9<O6S8y!ucA8v!%>,08z!uX-!$Pc$S8{!$Pfm?!#<'$i2c4__p!#RU$ci2d4__p!%=:$dS8|!}bE8LQ1{f7Q!#<<%f8!#<R&!#:>%}O2S8~O2Q1uf5f6!#<N$4kf;!sU%=Q4nO2Q!$Q8k!#<,%!s+$c!s+$dS90f0!$I2$!#e6%!$kA$8f!#OJ+_!#OJ'!#P0,!$l3$91!#<P-b!#<ZRfS!#<\'P!#<\E!#:k$!#Yi$!#<Q~!#<Qc!s+$`!s+$aO4!#9lS7|Q7~Q80Q!#`$p!#_N@1!#_Q4!$fia5z!$Pa092!#3A+!#J8E!%Pf$VQ5zO3S9!%Pg'94!$fTI95!uM&2b!#SN&yf1f2O2S96!$Q/0!|P%S97!#`u-!$s^+jO!#C]$!$Y/~!$Y/j8>!uc$fQ7n!#lt$98!#u/$!s<+8AO2S99!s<%!#C]+t!#B\/t!#4p&hQ2bO!%Jp$!#CJ&9:Q98Q99g022aS9;Q!#5R5f!#CR9!s1/f!sS&3Q!#Do$3G!s7%g023jQ1f!#Dw$O4!#Cw%!tS%2S9<!uR$n!#DC&nO2!#E&&lOBQ22Q22!sB&2!x[$=!#D3~!#D3~!$i&K!#D3-3oO3S9>O3S9?!#ZWM!#BM/8Q44O4S9@f4!#D=+!%`w-9AO4f2!sB'3!sB1B!#CW53!t043{!#C3v!#BlC!%Yr'!#en$9CQ4TQ!$t,'!#YGY!#5@%!#YG'8w!#Y+G!tw@UQ1MQ93Q5zO3!#Xx,7O2S9D!#Cmc8yO7S9E!#Y1e!$wa+9F!sua!#[W06O!#[O-9G!#Z8e!tLK4N!tG-H!#:SI!wv'9C!wv%!wk+S9IO!%]0/!$ocp!s+$^!s+$cS9J!#3BD!#Ek$!#Ea&2f!#lC,f!#Co$f9O!#9$+96f2O2!#[g$!#[C&9O2S9Kf<O2S9LQ4o!s=&:O2S9MQ!s%%!sd%1yf7f8O2S9Nf9O2f:O!%[IP!$poU!#Fc-S9Of0Q8fQ8gQ!#F&0!$pd<22fL!#F@,!#>D'MfO!#[bO!#F+~!#F+~!#F+~!#F+~!#F+D!%,2,5{!#DtJP!t=&5}!&9B$2!#Di8Qf!#zO&]O1Q1zp+01J!#Df~!#Dfq1!&S3%p!#xL&e!s9&8=O2e!#E,%7w!&P|$9R!~='!$38'!#E+$S!&B^$!#E+<9:Q7wQ9SQ!#De^9<!tG-!s0,!#a/%!u9,!#DE-1NQ1N!sI'!u:$T!#DE~!#DE~!#DE<!#DH43iQ9?!#aG49U!#D:K9Q3zO4S9Vf9!#_Z,2!sR;!s6%yQ1M!#8t$W!s]/O4S9X!s7/S9Y!&$x4!ss3!#E;$4!tN0!s{2Z!#E7+!sT%7!t41[!st31f5!st9S9\!#a{ww!#DpDTQ4F!#E^`4F!#E^1y!#E^dFQ4YQ!#b7L!#AZD4VQ8vO3S9]Q4DQ9C!#A]'^!#c<s=O6S9_O7S9`!#Fhe!wd+S9!#EBC!#F-~!#F-32P!#F-,b!#F-N!#YU'c!wR2d!#z6%9e!#F6ti2e4__x!sL%e!s+$!#FD1f!#5AG!#FG$!%Kd%f1f6!#FG,6!#FG$:!#FG$u!#E[$!#:S$f2f9!#FO2;O2S9gf>!#zl0:O2S9hQ!#FQ0f8!#5/$i!#FJ8S9j!#FSue!#FY6k!#FY9!#e]OQ1NfL!#;{%_O1!#ej&C!#FiO!#?I$!#Fi~!#Fix9R!#@t$fQ8=Q7vO!&\,$eOB!%%d+4pQ1>!s%$!$xQ2LQ6Fp+01D!$xT2!%jA82Q!%h319l!%/j+9l!%/j+9mf0!${Z-!$x&$JQ!&|0/Q!&{k2!$LT%FQ1AO2S9nf0Q1P!$SJ2C!tG%of2O3S9pO1O:Q!$id-1!$AK$9q!$AK19!$gT&!$l:01Q6LO2S9r!sU%!$f@-!$TB1C!$9Z$Q7iQ9oO1S9s!su&!%/%?1e!s/'!%+T&8\O1S9t!%08+9t!vW%6UO3S9uO3S9v!%/V'S9w!t{&!$z4$Nf1O2S9xO3S9y!}D-XS9!&uG$!s$$i2f2m'pB012f!%/f6!y$=MQ6Xp+01E!y$9!x_$O3S9{!xO&S9|!xRWG!'%=$!xO7!yx$S9}f3O3S9~!xO686O2S:!$Hs1Q!sQ$!xO2!$~}&!xE>D!xE-!$`b&3!%/t@86!xB0!x:$O3Q6^O3S:1O3S:2O3S:!x1+:4!x10O!x1$:5O3S:6!x10:7!x1,!x'1!$W;%!}c$E!}h%!$W;:9p!$V}7C!{/1!$W,%!{;%!$W,,!%/N$!y6=O!y6&G!y6%!xlYI!~@%:8!xo8F!xo$:9f!v@$:!xo1!xe4!sG$!xeUF!xe,:9O1S:;!xh,!wv/7=O3S:<!wm1=!wm5!vQ>P!vQ&H!|a12Q!|S+!u2&I!vbOJ!|P=!%@=$:>f6O3S:?!|P42!|P&@!vi3?!#5y72!$u8$:A!vsDG!vs->!|Z/!vp+1Rf4!{e%BQ1RfR!s2%CO3S:D!w&1E!w&3!{i&J!yW$!vn%!{i;:?!{i8G!tw1!{i&G!{i7!x56R!x5&J!x514!x53!%-F%!x5JL!{q&F!x88I!x8%Gf8O3S:H!x844!x8&I!x83H!{{6s!x-DI!x--GO1S:J!{{7wQ7GO3S:K!ww1L!ww,!v[5S!v[&K!v[15Q9{f1!v[/y!v[OM!{j%1!vX6J!vX%Mf9O3S:N!vX45!vX&O!vX3N!vX6z!vXDJ!vX-M!{`86|Q7JO3S:P!vU1Q!vS+!{F%!s'$M!y1%!$mmIKO1O1f:!$hF9K!ts+K!{\-K!{\6!&8:2!wy%M!wy17Q9{f3!%7]h8O<S:R!x`OP!|=&Sf4!xc6M!xc%Tf<O3S:U!xc48!xc&V!xc3U!xc5!%1T&!xc>M!xc-TO1S:W!xf678Q7QO3S:X!xf1Y!|;/!vb^9O<S:Z!vbOQ!|D%5!v_6N!v_%[f=O3S:\!v_49!v_&]!v_3\!v_6:!v_DN!v_-[!|D8!%2^$Y!#8u$^O3S:_!ve1`!|K0R!uV$!y?%!|KJO!|K$>!|K:O!tz+O!|K-O!#9%6!x1];O<S:a!x1OT!{m&bf8!x46Q!x4%cf@O3S:d!x44<!x4&e!x43d!x45!sU$!#>>$f!x>DQ!x>-cO1S:g!xA7FQ1Rf\!xA%hO3S:i!xA1j!{~-!v-JU!{9%9!v'6R!v'%kfAO3S:l!v'4=!v'&m!v'3l!v'8=!v'&n!v'DR!v'-k!{C9IQ1Rf]!v$%oO3S:p!v$1q!{A-V!u^$!xk%!{AJS!uq%rfB!{D:S!t{+S!{D-S!{D7!wOJW!zW&sf;!wR6T!t_%tfCO3!wO4@!wO&u!wO2!sj2!'%_$:vfD!sj$!wh5@!wh&w!whDU!wh-vO1S:x!wk7PQ1Rf`f1O2O3S:!#Sz0:z!zh+!tM'A!u=&{!u=AV!u=%|fE!u=:A!u=&}!u=DV!u=-|!z#81RfC!y|%~Q1Rfa!s2$;0O3S;1!uF0;!z-,Zp+01Yp+01X!z-KW!uJ$;3fF!z-:W!u&+W!z--W!z-7!u-+!vm%;4!vmAX!tI%5fG!vm:D!vm%;6!vmDY!vm,!t,+YO!#^-$;7!v|66aQ1Rfd!y8&;8!vp19!y62E!tW&!#;dDZ!tW6Z!tU%;!xU;G!xI%!s2$e!t`%!t]1=!xM&^p+01]p+01\!xMK[!tJ%>fJ!xM:[!u1+[!xM-[!xM?G!v+&?!v+D\!v+6\!w]%!v%9J!v%%@Q1Rfh!v%7Ag024NS;!#~#$!yi4^!ue%C!%6k+^!%6k8^!uW'Q!%6_'^!sC22S;DO3S;EO!%0W,!$~$/!%5>$S;F!%0]';Gf5!vz%Q;D!%5l$;CO1S;HO2S;Ig024jS;JQ1AQ;CQ;DO3!%#&'1RfI!|F&K!|F/;I!vI&!uj%!vi/_!vi%!tl,1RfK!sj&L!}20!x\'`!%+V$!sx%!u&%!$JY'_O1Q!%2\'_!%2\agO!x7$M!${42hO!$x[8i!sV%N!$x^';O!s/'P!${75j!${75;Q!${7;!%[d$;R!${:1;!${:z25!u]92!'ap$!uZ+!$&Q;Q84Q!%13+2;!%13$!%yQ~!%yQr!%/C;f!#rS+!{,-2!{K<`!{K6LQ6ZO2!#4,Ca!t#%!%?u%!{V'3!t#,!{V,`!{Vb!{>%!{S2i!xt-!z;0!'>94p+01k!'><I!sR&O2S;U!{81!{5{6!{5:7!{5/!{2J<!{2$20!{2~!{2}!%A~$!z:G`!v9%!s401O3g026<fHfL!%zx?MQ9mfI!#Zb00!&%461Q12Q!&$r$S;V!#<H%1S;W!#x1+;W!#x1+;X!s|&O!&lW,!&o>$N!&lN,XO!%|mFNQ9{fJ!ts9!tO$O3S;Y!sH&!t?5O!t?7!#@w%fp+01ep+01d!#@wJcO1O1!#>5+c!#>58!&%q$!#>5/c!sC1S;Z!%K$;!sQ2!#Ab%!sz+!#Ab-!&uf79{fL!vN3;Y!s:&!v@%!&uF%XO!#ef5QQ9{f!#`h11Q;Y!s:&!w%0xQ1RfR!w%/!vy&jp+01ip+01h!vyKg!vy1g!vy9g!vy5g!sC1S;[!vy<!sQ2!vy&g!vy6!#hr29{!&y[23Q;Y!&yO6yQ1RfU!v2/g027VS;\!s^$!&Xr[Q!u0&!%t9$!s0&f5Q!&Xs]Uf5Q5jQ5kfIQ4uQ5nf2f1!$cU%W!s+$XOA!%F[+UQ5pO2S;]!s6$Q!&Wf,p!#8z%!%FC+;^!s^,s!s^&_Q!s<-p+01J!s?&`!s?3l!s?$Q;^!xx%;`p+01E!&XP&;_fbQ5p!%Fn+5p!%Fn%O2O6Q;]f<!sE3:!%Ak$;a!#6d$Rf5!tI&bf0!&YO3UQ5rO2S;c!u^3b!u^6d!u^0!s^$eQ!s<-!u^&!s?$f!s?3l!s?$Q;dp+01eQ;f!u^&!&Z6$;efbQ5r!u?-r!%IN&;g!ua%cf<!sH3!ua'h!ua-!tL$if0!&[8bp+02!|8$S;j!#?m123O!#=T84O!#=T,!#Ei&k!#@#425!#H<6l!#@&:!#F{$S;m!#H<2n!#@,z@!uW:!%Id$;o!#H?+p!$sP~!$sP4!'=F$!$bH+;q!$ArC!&['C6>Q5{O7S;r!$@jJS;s!$?c&u!&[-%;tQ!&Zw%t!&Zw%S;uQ!&Zq?;vf0!|w%2F!#7S&2FO1fzp+02:!&Zx~!&Zxq!|rS;jQ;kQ;lQ!{$q!zK=!$Dn%!%[HU!%-AO3O6!&MV1g!ygH?S;w!$Fa&{f1Q6@O2Q6B!yJ4?S;xf!%''/2!'}4%!s2'!#Jb$!$\[~!$\[oOF!#G5=6Q;X!'7^2!#I&41Q!#Hu-y!#Hu,y!#Hu,z!'8/+!&Dk7aO2S;!#h{$y!#;C+!#>,,2O1S;|!#A4'!$:r01a!&C_$;}!$:K&;~!t,&!&>S$8!#_`3!&4j%!#J4E7Q;YfS!#J49y!#J4$<0!sH&!uV:5rO2S<1!uV0l!uV+!&np$<2O1S<3!uY:5r!uY%<4!uY'<5!uY09!uYA!#GS%op+01np+01m!#GSJl!#GS0l!#GS8!&5-'Q<2!#G:;!ui2!#G:%lO!#K5H9Q;YfU!wO3<0!s:&!wA5!w72n!tL+!&4K$1S<6!w4%!vi/7<!vc7!t\5:Q;YfV!#L&2<0!s:&!t\&!&CU2!xw%7!tf0o!tf+!&44$1!tc3mQ1Rf<!xN9!xF%23p+022p+021!xFJ20!xF020!xF82!%yt'!t~+20!sC2!x\:!sN3S<8!x_%20O!#LsB<Q;YfX!#Ls2<0!s:&O!$:A-!v{'4!v{&9!v{/22!tS+!#D{$<:!v~5wQ7I!vx6!$7o+!sM$;i!t#03!t#+3!w|9|Q1Rf@f!tC$;!t,3!w}&7p+026p+025!w}K4!w}14!w}94!w}54!sC2!w};!sN2!wz&!s2$S<<!w}2!&>R3!wJ%=!vI06!sx+6!sl%>!vL478Q:~!vC4!t%/9!t%&?!t%07!t%+7!wL8!$10$D!wL%@O!&7K2p+02;p+02:p+029!wJK8!wJ18!wJ98!wJ58!sC2!wJ;!sN2!wJ&!s2$S<A!wJ2!vA+;!vA&B!vA09!sr+9!vA9FQ;!#5J1g028gS<C!#VD`b!u,&;O1!uP,;!t\+;!uD%Df=f5!#R7+F!#rL$<EQ1!%tv8!so'<!so+!zR$S<F!uR%!#S3%<G!sz,f!sz&HQ!s<,!sx,<D!#8Z$IQ<GQ3!#9/$IO2Q<HfKO6Q<E!$&'$1O6Q:mf0!%uT2<4O2O2S<JO2S<K!#U2-F!$X|&^!#>c%LO2S<M!uO3_!u:'!u3-N!u3/!s^%OQ!s<-p+01E!s?&P!s?3[!s?&Q!s?22=!s?$Q<!#4%$Q<Qp+01VQ<L!uS$<PfsQ<L!uS,<L!#X9-<OfM!sE3!#UV%<R!sH%MfA!ss'1Rf!t<%S<Sf0!s^3!vR%O2S<T!#UxaC!xj%U!#Ux2DO!#SG8E!|J%!#Ux/<V!#Ux5F!#Ux5<W!#Ux;F!s~2!sU$X!#UuzQ!uT:R!tT/S<Y!'%{]s!$z^+8nQ3rO2S<Z!$zV,<[!%?lP6O4f8Q48!$zP$!$x>'!'{aF41!%rC/<\O!'{9/!%?x59@!'z\%<]!#X<`!$r3$!us$!%;i1<!%nkD!'wma!%\\$!%:'$C!%M[%5zQ<^O3S<`!'wF'!$vMe!$st+<!$uaf<^!su+b!$vXk6!$vX,<c!$xCd!%>L-!#],;!wgDD!wg&5zQ9CO3S<d!tr+e!'tw4!'/Rq<f!'rwA6f1O2Q!'r`'2Q1ff4Q1yf3f8!#?c&!$vb+5O2!$v_+9MQ1{Q4kQ1tf8Q1ff9f:O2S<gO2S<hO!%>9P!#5i&!'00T<if!%r}+2WO!%r}%<j!s8/!'0$A!sN+g!s0+_!s0&p+02Dp+02Fp+02Ip+02Kp,6Hxbeg0!'s+F!x-$!#aX~!#aX~!#aX><UQ<VQ<WQ!#:cp!#:1_^!%Ry,pO3S<k!%5c2<l!#:1M3zO4S<m!%RP/<n!%5f+!#9|25f!+860<o!#:^,9B!#9}'48f8Q9A!%4&H!%3QC!%m1&2QO2S<p!%1so<pO3!#8N/!#:qM!%,e&!#5&rq!#5&?uf1!%j{$t!%\D$7O2f!%,A%9K!#4P$r!+$B,!sL$6f7O2S<sf8!#4eK!#4YWtf0Q!#4G0b!s0+!%'{>!#4Q6p+01Lp!#QS&F!#49E?!w=$!#hA~!#hA~!#hA&>Q;zfc!#`q26J!s:&!#`q4!'2/,P0Q1yQ<F!#Mh,2!#O@$u!#e&96LQ5j!'0b26VQ!#ZM2S<v!#Kv$!zc$!#gT@?Q<0!'7p46Y!'5V/!'%T9!u8%!#R@'=!#:]'=!#U[,!s2$S<w!uQ%x!uQ;Z!#gU%y!#gU'z!uW,1RfA!#b,4S<{!u]/!#Xm%@p+02?p+02>!#XmJ=!#Xm0=!#Xm8=O!#Xm3!uh2!#Xm/<w!#XE2!wD6AQ<0ff!wD6f!wDT?!tZ+?!wD-?!yl,!#nK%!vv/!#]Y2S<}!u%%!tx5BQ<0!'0A21Q6Y!'/l0!#ge,!'+2,!tx2!&b+'!#~u&_!s2+!#[5,!tu+mQ!#^G2S<!+|U$!x_%Dp+02Cp+02!&``J2!&``$=0!xb,!&``82A!xb5A!sC1S=1!#^T;!sQ4!ub'!s5&3O1S=4!y;0!w;1DQ<0fi!#g}26Y!s:&!#g}4!'&V,!w;2!%,_'2!%,_,!s2%!w;7w!#_J3S=5O!#h45!'%&,!t@2D!t@+D!t@-D!t@;|Q!'4r2S=6!xS+!wk$Gp+02F!xSKE!~41E!xP9E!xP5E!sC2!xM;!sN2!uW&!sw+!xD-!#hD-74!vO;!%%_'2!%%_,!s2%!vO6!'#3$Kf!y`$7!vX38O!#h\,!'#&,!tA2H!tA+H!tA-H!tA;<Q!'/x2S=9!wh&Lp+02Kp+02J!whKI!wh1I!wh9I!wh5I!sC2!wh;!sN2!uU&I!wh6!uW&B!vG;J!sp+J!sp-J!vG;FQ:5!vG3:g02:8S=;p+02Op+02Nf=p+02MfsQ2U!vA9L!#4X$<!vD,L!vD9L!vD5L!sC1S==O2S=>O3S=!%0x7!sW5@!u^&!s5&AO1S=BO2S=Cg02;TS=D!#4\,!uH$Q2U!uI$!#4b/!#|u%@!s@,S=E!#5#'=Q6Yfs!s=&Fp+01aQ!t#%!sK,!#fw$6X!sh/GQ=Ff~!sQ'G!sv+wQ9{!sv+HQ=Ffo!sK'H!sK+WQ;!tC,IQ=FfS!sK'I!sK+NQ<0!sK&Q=FfJf9O6!s$'f5!$yr^=O<S=JeQ!s&-S=Kfg!$rPJ2O!$rP$=LfsQ1PQ=?O1O:S=MeQ!s&'!spE!sc+CO1O:e!#n$4=AO2O1Q!#ln/g02<aS=N!#pE%2P0!y\3M!y\+M!yM%O!y\&!%0p%S=PO3!#mS+!#o%%1ZQ!s{0=BO3O1S=QO2Q:nf1!$To':nQ=QO3S=ReQ!s&'!s@+!sl2g02=oS=S!uY$S=T!tF%!u`%!&y9&=>!$fd$=<O1S=UO2S=V!sD$!te%Rf>!#qD$=WQ!$gM,=X!sk'!|>'!sZ,=W!#r_7M!$f8$S=Y!#38$!sp%!#pG+N!t6&ZQ!#sP8=O!s^-YS=[!sa,W!sa&\Q!s</w!s<&]!s<-!su-@!wS%^Q=[!wJ&=^O2Q=]f\O6Q=\fR!#sM&=ZfAQ86Q<JO2S=_!#s_:y!#6P$S=`O6Q=U!$`%'!v<$!#pC^T!y^%a!#pC2!+wK6p+02!+wN5S=b!#pC5!+wT5S=c!#pC;!+wZ5S=d!#pCzb!uT:!+q3/S=e!$`DIh!#au$\O!$`D~!$`DqS=f!~V,m!|d8LO1Q!}l%!%-t%S=heQ=he!s]8=V!sK%e!~X$?O1S=iQ!$r+$=<Q!#;b$j!tA;g!#3M%k!sj'!~`&bQ=>O1S=l!#3=1!++c$!&}D0=m!~O/5rO2S=n!~O3!#=W&!#6H3o!~^,fB!#zR$!si%pf0!$Qb2!}E,q!uG+=pQ1ZQ==!vF%reQ=re!sA1l!v<&b!v<&sg02?KS=t!vA0u!sx21b!v9&v!v70i!v7&w!v72!$#M%h!$#M$=xO!,Sj-!$w9%=y!vR,z!vR/=xO2S={!#5{6I0Q1i!#9`/|!#6,+}!#6,-!sk%~Q!s</w!s<%>0!s</!#?_$!s?%1!s?3l!s?&2!s?22!tt%Q=}p+02EQ>2p+01gQ=xO1O6Q>1!$%E$=x!ww,=x!$V}&>3O2O6Q>0f^!sH3!$$M%>4!sH$=~fR!sy'={fA!sT3!$$C'>5!$$o&!t}%6f0!sR4!yC'>7!xI+>6!vw5!#E<&3S>8eQ>8e!sR8=w!|t+i!y^%>9g02@`S>:!y^/>;!t;<!yf%><!|y2l!yh%>=!yh9k!yh%>>!}/5>?!y[/>>O2S>@!y[3l!yS'1S>A!yQ+>B!yQ/!sa%CQ!s</w!s<&D!s</!yQ%!s?%E!s?3l!s?&F!s?22!tj%Q>Bp+02DQ>F!yQ%>>!yQ%E!yQ%>>!x,,>>!yQ+G!yQ%Df^!sH3!yQ'H!sH%CfR!sy+@fA!sT3!yQ,I!yQ'!t}%Jf0!sR4!yQ+K!x<,J!vm,L!$2H$S>LeQ>Le!sH0>=!y=&l!y=&Mg02B4S>N!y=0O!t#4!y5&P!y30o!y3&Q!y39n!y3&R!y36S!y30RO2S>T!y33o!y3-U!y3,V!y30!sa$WQ!s</w!s<&X!s</!y3&!s?$Y!s?3l!s?&Z!s?22!tj%Q>Vp+02CQ>Z!y3&R!x8%Y!y3&R!wg-R!y3+[!xi%Xf^!sH3!y3'\!sH%WfR!sy+TfA!sT3!y3,]!y3+!t}$^f0!sR4!y3+_!x2,^!vm,!y3+`eQ>`e!sH0>Q!y3&o!y3&ag02CJS>b!y30c!t#4!y3&d!y3,!xG&!xw&p!xw&eO2S>f!xU0!w+$PQ!sA%g!xS,h!xS0!sD$iQ!s</w!s<&j!s</!xS&!s?$k!s?3l!s?&l!s?22N!s?$Q>hp+02BQ>l!xS&e!wX%k!xS&e!w/-e!xS+m!x1%jf^!sH3!xS'n!sH%ifR!sy+ffA!sT3!xS,o!xS+!t}$pf0!sR4!xS+!#?P+>p!uD&O!s^&rO3S>seQ!s&/!wa5r!wa&tO2S>u!wa8!sA$v!wa,w!wa0!sD$xQ!s</w!s<&y!s</!wa&!s?$z!s?3l!s?&{!s?22N!s?$Q>wp+02AQ>{!wa&t!vf%z!wa&t!v=-t!wa+|!w?%yf^!sH3!wa'}!sH%xfR!sy+ufA!sT3!wa,~!wa+tO2S?0f0!sR4!wa'?!#SG+?0!wa,!s^$2O3S?3eQ!s&/5oQ1MQ!#FQ%{Q24Q6@!#pw%\S?!&BIT=aQ=bQ=cQ!#MFp!#Ll<!'2RJ3n!&t'$?5!$&{2?6!$&{K6!$>-$!'2I-!$>3J6Q!'2=&!$'['?7!'1f'8Vf6Q8W!$=t%?8!$&}f!&c\'?9!$%vC!$h\9OQ8[O7S?:!sgZ8^Q4gO7S?;!$:UCF!$;Ad!&4^D!&4%-!u$994!vzA93!&rG/!$;R&S?<!$;Sk!&3p%S?=!'/><iQ1{Q8cf7O2S?>!&3k%uf2!,uD%S??Q!,-c2tQ1|Q9NO2S?@Q1uQ9N!sS&!$,@7!s+;!$,XH!'/+&?Af!$ml0!%DC+o!s5&!$;?$?B!s8/!$;<B!sK$!sv'p!%M@%2Wp+02Yp+02\!$,n~!$,n~!$,n6!x',==!vZ%==!xU+CeQ?Ce!sI-l!sI&l!sI&eQ=sQ!#Tv$!sJ+v!sJ&v!sJ+!#8T%V!&iQ$D`S?DQ22f0Q=PQ1b!#nj2!#GB$?E!#nj+M!#nj8!#TM%O2Q=oO2S?FO3S?GO1S?HO!&zC$\!#9w/!tD$!#f,%?F!#f,$?!,C3$?IQ=Pf0!s]2!#ek/!sd%=YQ=PQ=o!sP+!#:`~!#:`j!~A6!#:c-<ZQ3u!$QM,!$Oda<!,Cy1?J!$;fM!t?W!&i9$!$Jp'!&v6'<^O3S?K!$OYK!#8sD!$NWD!$Mz~!$Mz+!$OeF!u|$9c!$Mw$?!'0L'?M!sdA?LQ4YQ9c!#9x1!$NL{?N!$NLC0!$NL-4Q1ff3Q1yf2!$NL'4o!$N@2!#iw%yQ!&E|$S?O!#4C$?OQ9i!#:4S!#::N!$@l0?Pf0Q!#9t0!$N5@_!sN+!#:%+g!#:%+!#{]$Wp+02Z!#:%%!$N5~!$N5~!$N5>!#6j%@Q=BQ==O4eQ=UQ=fO6!s@'g!s@'S?QeQ!s&$!s?%V!s?$l!sY$!#:8%=iQ=j!sa,kQ=TQ=vO4!#:6&!#a<%{Q!-48&!#p4&Q?!$/[&2!#8e/!#[`%!y|+lQ?FO1S?R!yz&R!sh%f0O2S?S!se,p+02<!s^/!#9T%!#@A%!s5'!#q\/!$%i$?T!#<~$UeQ?U!#<~,>!#=I%>=!s[&>!&,#%eQ>aQ>cO6Q>MQ!#^7$!sZ+P!sZ&P!sZ'd!sZ'!uU2!v-+}!u:,S?Vp+02;!u=-o!u=1!s5'!#BX%WO2S?XeQ?X!u-/Q!tR&Q!t'&!t~,!sJ,d!sJ&d!sJ+!#=c%w!tn-tf0Q!-:L$!tn'Yp+02:!tn-!#h@+!s8$!s5'!s]&S?ZeQ?Z!#@s-w!sP%=w!sI&eQ>9Q!#h3$!tk+<!sJ%><!sJ+!#@s,!sK$z!'bU'\S?[!#?86!sL$Q=Y!yu+!#?2~!#?2~MQ<[!#RCK7!#RC$!'Fl'7!'FM/?\!#RSM!'GX,!'^Q07!$i]0!s@,!&p/M!#R&T^!#?ID!$gOD!#?#q<!$Vn%S?]!#=Uo?S?^!x|<5}Q1{Q6!&\a$!#P7/tf6Q1f!&\{$!$VUw?S?_!#<a3!#OWG!#<T&!&ti$!#<W,\!'WmL!#:]$!#:o,!#<I~!#<IX!#<7&!#4'%gO2S?`eQ?`!&uE&=VO2e!#;{'!s:&k!#586ff0Q?HO!&[z$!#;h/!#a#%tQ1fQ?If0!sJ7!#5a3fQ=YQ=o!sR1!#5i~!#5ig!{_0!,+-9!#5?&!#5-,S?af1Q3~O4S?b!$vk`!$bu&!'0F3!#3,+!sfE9c!#JP&C!&j/$?c!st2!#3ATS?d!v<0!yJ&f2!$b\&!&|0$f!'E&%?e!$pr$!s2$f!&ho$!~bAS?gf0Q1N!#ZL+!#G]:LO!tz%!}X~!}XxfQ=g!#Z7%NO2S?heQ?h!&f1&=V!#Z/%N!#Z#-!}p/fQ=k!#Z/%NO2eOIi2g4Hfr!wy%gi2h2D!%aB$h!'DZ$n201100001012!s/$00i2i1!,:u$ii2j3HK!sd%j!sX=!sS'k4Hms!sT%k!sT'1!sT<l2R!sR%l!t$712]!tZ$m1e!vF$mi2n4Hfr!+4i$ni2o3C!zI&o!thEp3HK!s`%p!sSEq4Hms!sT%q!u=Er2R!sR%r!u==!u8's4Hfr!#\8$si2t4Hms!s4%t!t6+0!t6;u2R!sR%u!t6Ev2B!,fk$vi2w3B1!}u%w!s+%!%Ki%ap+01`p+01_!$S?;;E!%J~7!&-o1S?i!#R#$!&/C+!s$$1O5S?jeQ?jei2x4Hfr!#v|$!+'9$v!wOC!s+$w!wuEy3HM!t#%y!sSEz3HK!sS%z!sSE{4Hms!sT%{!xwE|2m!sR%|!wg?!sR%}2R!sR%}!x;E~2f!x;%~Q7k!&#_+@!&#_aH!x%%k!&#b2IO!$D-7!&W[$S?l!#CM0S?m!&#w5K!$F_5?n!$F_/!+<^/!sF$o!$FPy!&A%$!uH6W!uH%p!tW'S?q!$FSH1\!#m>$PO!$FS~!$FSr?rO6Q7dg02F2S?sQ7c!yVT?kQ?mQ?nQ!wsq!w>=!#ta;!#|T,!#z}D!#zPD!#z1D!#yj~!#yj~!#yj;!-2>$!-23$9!$$H$t!#g',S?u!#PV$v!#z$tw!#z$>?>Q!#ye4!#yZ'2|O!#yZ~^S?!%hH1!&Dy$S?y!#^''1\!#^''z!s8/!#Q+A!sK%!sy'fPp+01Kp!&f=&P!%$J~!%$J~!%$J72O6!#?L%!+R2$p+01A!$keBjQ7eO3S?{!#?Z-7lQ7u!#?:0eQ1_Q?{O1g02GLS?|!sd-O6Q1g!sC$!$Se%!s>,!t^J7g!#@|&gQ7gO!+_D$!&+}3e!+`]%7eO2g02HbS?}!s6%!#6R~!#6R~1!'dR7pO3S?~!'dDG!$3_'!s<0}!+?o2!#S$-6!#`;-S@0!#`d0!#aC,?7f6Q!+>oG!%DzDYQ!%8,K!$3o_!#{y?p!$1m1!t6D_!#90d!+;nPJ!tV<!w#E!#9?,S@1!#bo%@2!#9?s@3!'A&<uf0f4O2Q!$4=,6!/&['!%H\+3O2S@4Q!,QR+{!sD/7O2S@5!,Qg$!#9p~1!uD$6f0Q?yQ!#9L0b!#9VN!#9L~!#9L~!#9LG!wb1!#Lt+!#IR%!#M'+!wo$e!sU27f!sN%7f!sG'O3O!-=1$V!s+$!#P~$Z!s+$Vi303HolpB0130!+lP$t!+p/%!+p=%O!+p6'Y!+p6<Y!+p677]Q!,N1$O2S@7!+oy,!s3$O2Q=;!#:I+fIp+!+si%AQ2UQ7bQ!${E21B!${E$1A!%1%0_!${B$!s=3IQ6Y!s=,fTf2O6fAf}!&k}KC!$xS$@8!sl%1P!wO':S@9eQ!s&'!suE!sh,Q7bO1O:ef=!$Y8+I!&`|$@:Q!$wK27a!$vP$S@;eQ!s&'!s^%!sT6=S!t+$S@<!$w--!t1$_!$tY$@=!$OY-8;!$OL'@>!$N_/B!sU$Q@>fyQ@=fZ!$tW%S@?Q;Kf8Q86Q!+_D/!&_60!#Y2$!+t^&@@O3S@AeQ!s&'!sY9!u1&B!$bo-!u1&5rO2S@C!$Qd/!&?x&A!%i^/@D!u=25rO2Q@DfzQ@CfZ!&>A&!w:$!s|%Ef8Q5rQ!&?:%!vy&E!t-,!+tY$@FO3S@GeQ!s&'!sO1!u2&H!u04=xO2S@I!u03!$fq-!+bd&!u:,J!u:2=xO2Q@JfxQ@IfZ!$h`&!u:$!t-%Kf8Q=xQ!$iO%!ti&K!t85!wX+LO3S@MeQ!s&'!sY9!uL&N!wX6>>O2S@O!uN3l!wX6P!uD2>>O2Q@PfwQ@OfZ!$dS&!uD$!s|%Qf8Q>>Q!$eB%!ti&Q!t-,!wX&RO3S@SeQ!s&'!sO1!u2&T!u05RO2S@U!u03o!u06V!u03RO2Q@VfvQ@UfZ!$`P&!u0%!s|$Wf8Q>RQ!$a?%!t_&W!t-,!u0&XO3S@YeQ!s&'!sO1!u0&Z!u05eO2S@[!u00!th$D!sA$!u-,\!u-3!s_$]Q@\fuQ@[fZ!$]-&!u1%!sD$^f8Q>eQ!$]u%!t`&^!si&C!sK&_O3S@`eQ!s&/!to/tO2S@a!to8t!to/b!to3!s_$cQ@bftQ@afZ!$Z<&!to%!sD$df8Q>tQ!$['%!to&d!to,!sK$eO3S@feQ!s&/!#Kl~!#KlgQ6?Q!,b|%p!#_X+M!#_X~!#_Xp!$3X,!#61'!#@8$!s5'!$MM&@geQ!s&'!s[+@H!sT%@H!$M,'!wz~!wzj!#P\/!#{b1!#{=D9I!#^;C2!#^;E9IO7S@h!#K0V!#Ja0!+&n&!&L$$@i!#zg'2`!xK-y!-#}%@j!#{%'@jf4O2f5!xL%k!#J4Ff0Q22!#Id-!#[y'!$Q{&fLfi!#F/%!$Bq~!$Bqp!#A&'Q7a!{n-4S@leQ!s&/!sU%@BQ@<Q@HO4efoQ!$A00!|O-!s5'!#l</!,7I$@m!w;%neQ!s&'!|a,T!|a&T!s_&@Z!#Zp$efnQ!$@-0!t;-!s5'!$?<%S@oeQ!s&'!t%,Z!t%&Z!$?c&fm!$?91!sy't!s5,!$?9&@peQ!s&'!sy,N!sT%@N!$>q'!~_~!~_j9PQ!+'_,!{/$zp+01IO!+'_~!+'_|!yk&qeS@rQ@qe!s&$!sG%@B!#7:~!#7:u!$3s9}!$3^&@s!#7GC!#\0+9d!#6\NS@t!#6V1!#6S&u!-7B%Q?ef3!$1v<S@v!$1p,!yo%!yy'!wn%!&[L~!&[Lp!#9N%!#5p'!#>]/NO2S@weQ!s&'!#9G%B!#>N%!$1L$!so$!#W\5p!#WU'n200212Y!$#9$21100!$#G$fIf?O2i312b0pB213!$#A$YQ2Nfzfyfx!#j45!,Rh$7TQ5!,KL0w!,KL5w!#jH&S@x!,KL+w!sC2O2S@y!#k-+@yO1Q1_!s-$!$ex%@x!,KL8e!twE!,Ta$@xO1S@zQ1b!s1&{O!,T@0!tn+@{Q@z!tf,|!tf-|!tf&|!tfEi324Hfr2!wJ$2i333A25!s3$3!$,?C342A1!sR$4!sRE53HK!t4%5!$/hGZ!$-8C362R!sx%6!$,dC373Hk!yJ$37!z?-!z9%7!se+!$445!zq%012U!sX%i383Hw!tR$38f0O1g02J8Q4!w:$!%#2$9!-X,<G!-X,+7R!-Zp4!,V=%!s>51t!s2&!-\x,Q5S!,W,$!sU/!-Uy%0!sp6]!sp-]!sp1!,W,1!-jz&_O1Q!-jc6_!sd0S@}Q!-SQ+!-jc3!+g#$@~Q@}O!-jcA_O1!sL$SA0O2Q!-jR$A0!-TM5O!-Tt&@~Q!-Tt:!{L$SA1!t<&!-U{/!v4-!tm%A2Q!-U{6A2Q!-U{=SA3!t>1!,Y`6bQ2Ufa!%^9$A4!s=+!-i6%f2Q5BQ!-ge2!sV&!-Zr$dfc!sk$!#3<7!-gT0Q!-e'$a!#57%!wF%a!uW%!&sk$A6!-e-+A6O!-e-3A7O1SA8Q1bQ!s1%9O!-e-EA7!s|&A9QA8!#4B&!tT$!-e-$A:!va$!#7//TQA:!y\/A;!-e-+A!&O-$!s-$!#59'A<!#59+A<!#59$A<!sG'QA:!wS01QA7!wd3!,dI0!vE'!x|/a!v$,=O1SA>!t\$!s1$?!u72A=!uk'?QA>!tt,@!tt-@!tt&@!tt,=!tc1!u&1!#7=&pB112U!s+$!,]C%!ts/^O!}j,A!-qT/!yw05B!y^-!-dz&a!~1&SAA!~43a!~41ABQ1b!v/%!~4,A5QAB!}}CaO1!sL$SAC!}},C!}}?A5!t:-!}}4SAD!-ep0AA!-aN-AD!-ep9b!#4m'!-a{6y!sI'!uj/EQ!-_^$!#4x7!s>$SAFQAE!uyCbO1!sL$SAG!uy,G!uy@F!tI-!uy4!-f`'ffefd!#?&A!~d%c!~d0!'63'SAH!~a-H!~a6IO1SAJ!{_$!s1$K!~aHI!{t'KQAJ!~a7!$hi$!~a3L!wE0M!~a-M!~a&!%%5'O2SA!,n6,A!,n6%A!,n6+AL!~a3I!#A,8f!-hB0d!y?Ee!y?2OQ1bfe!y?:!s>$SAPQAO!y?CeO1!sL$SAQ!y?,Q!y?@P!tI-!y?;!-i/+g!uR$!-i%,!s7%O2g02JQ!#w2$!&_iYQ1Ofk!'g{$iQ1P!/;1$[!s,%bfhO1fH!'7:^jfH!'7:%gQ!'7:$E!'7:4ffg02KbfkO1!#i4+jQ!-h&8i!#m%-feQ1RfH!-gz$C!'5Q3j!#sY$AR!sm3b!sm2c!sm&r!sm%!-goap!yQ%S!-go/q!x[$!$I@0!,zx$!$K\1AT!$K\1f!/]E6AU!%k:7!,zS$!$Ke1AV!#UFS!#Te8!'28D!'1cCg02M=!$4#8tO6SAW!#e^B6>!$2GCfQ;q!%+;&!#V#F!ud&;!-4w$M!+j7$3SAXg02MaSAY!vl%Q;uQ1!,G&&3!x;$f3f4O2SAZ!$0l9!#VI'!}~%{!#4/,fLfRp,7Hwnext0!$a&/!#m<~!#m<2!zN$2:!zY%!/:;$!-;~$!#\OUASQATQAUQ!z/V!$RnE!$-5%A[!u+&@!';s'SA\!#\rT!#\bD<!$9J+<e!#\bN!#\_-f0Q?eO2!+q#%f!#kx%A]!#\_<f0!#9W+!'%y1EO1fL!#\^~!#\^u!#9C$2A!yh~!yhS!yE>66Q!-eJ+!w9&!/O|&!s5+g!s0+_!s0+!&\QD!x+$qfsfvfw!-eV~!-eV~!-eVg!xD~!xD;!#}g/EO1fu!$^>~!$^>qL!&P[=I!'8u%5A!-ah,A!-ah+!-K<1!#SG$<!#G:+i!03?&A^!#AM&!/Ar<11Q2RO1!s$/SA_!tG,A_!'<~+A`Q!-`o3!-L3-!&TQ9!'aN$!04\$!t[$O2O!#PF+!#C]$0Q1YO2Q1ZQA^!sC+uQ!u80!s~%!-_4$!u_$j!u_+aO1SAbO!&>j%Q!+W<@YQ9uO3!&UX5!&D/2!tx$!s$$pB!&UYCJQ5Bfk!wa<AaQ!-Mu&!wR&!w+$O3SAc!-794k!vt;[!vt8j!vt<5pO2SAdQAb!vr,!tX/!s|%]!vr,k!vr&!#Gp$1!-^\C5pQ:1O3O3SAe!vo&SAf!vr,6xO3SAg!vu?Q2Nfmflfk!#SFGj!#SF/!up%1O2SAh!#SF,h!#SF5iO1SAjQ1bQ!s1%k!#SFGi!#SF&kQAj!#SF6!'?z$!#SF2l!#QL/m!#SF,m!#SF%mO!#SF,n!#SF,n!#SF%!'?U%O2QAl!#SF2i!#SF<!zY6LQ5Bfm!#3<Al!|[+oQ1b!-Q$$Q!zZ7m!zZQl!zZ7Ad!~I$o!~I/!tE-!zU5m!tl+pO1SAq!z[/!z,/9!z,$r!z,9!v85MQ5Bfn!v81!-`U,ApQ1b!/7+$!v%8n!v%/!&ZT8!v%/mO!}]91!}]&sQAq!v-,!tJ-!s|&l!v-,n!}]8AfQ!+_</!-cG+2Nfqfpfo!|qHn!|q0!zF+SAt!|q-t!|q6uO1SAv!{M$!s1$w!|qHu!|q'wQAv!|q7!-HT$!|q3x!|q0y!|q-!-H\$!s-$!|q,z!|q-z!|q&z!sG'QAx!|q3u!|q<!yY1OQ5Bfp!yY13!|k3o!wu&Q!-Uo'!ye7p!ye/!&\~8!ye/p!ye:4!#Y]%!yB'p!|J+{!|~/{Q1b!sj%!t5'u!sZ,q!sZ+|O1SA}!|~9wQ:C!#;y8Q!&]w<!u9/q!u97;bQA}!tv,|Q1b!#Ya&!sr%!'UH'!-Ue$!{n8!sQ&|Q1RfSf!y9$~!ty7Q2Nfuft!&V;$!|$Dr!|$0r!{`+B0!|$,B0!|$5B1O1SB2Q1bQ!s1%3!|$GB1!s|&B3QB2!|$6B!'H:$!|$2B4!|$/B5!|$,B5!|$%B!0l4&2O2SB6!|$,B6!|$%B!0ka&2QB4!|$2B1!|$<!&`09!x`/t!zs:8!zs2t!z?'B7!zs-B7Q1b!sj%!t5'6!sZ,u!sZ+8O1SB9!y%8!&a$$V!y%$B:!y%8!u:,:!u:8u!u::9!#7n$B;QB9!u%,8Q!-Xa1!-a:%!u%$v!z~A!'KO$W!t{%!'Va5Q2Nfyfxfw!z|Hv!z|0v!z\,=!z|-=!z|6>O1SB?!yX$!s1$@!z|H!-am&B@QB?!z|7A!z|8A!z|0B!z|-B!z|&B!z|/C!z|-C!z|&!+r8'QBA!z|3!-buB!-bk4!xb$w!xb:<!zv2x!zB+D!zv/DQ!-\<'!t5&D!sZ,y!sZ+EO1SBF!xy9FQ1RfZ!xy%G!xy6!td/=!zH&HQBF!tS,EQ!-]P&!sz'H!tS,z!zHBIQ1Rf[!tM%!'XF3Q2Nf}f|f{!zFHz!zF0!#<s'SBJ!zF-J!zF6KO1SBL!xz$!s1$M!zFH!-cr&BMQBL!zF7N!zF8N!zF0O!zF-!+^W$!s-$!zF,P!zF-P!zF&P!zF,N!zF3K!zFB1Rf?!yr2{!wi-!xB&!s?%|!#?E,|!xN-!+SQ$\!sj/}!z&+Q!xX;PQ1Rf^!xX%R!xX4!yb&QQ!-`]$!t:/B!t:2~!yiA!+T?$_!t7%S!t71!%%V%!%%Q$p+01@!ypH~!yp0~!yP,T!yp-T!yp6UO1SBV!xL$!s1$W!ypH!/o4&BWQBV!yp7X!yp8X!yp0Y!yp-Y!yp&Y!yp/Z!yp-Z!yp&!/nW'QBX!yp3U!yp=!yG&!$Cr&!yJ&!$Cw,!x9'D!x91p!,My%!#BI>aQ1Rfb!x<%[!x<25!%Y&$!sq'B!wH0SB\Q!-\%'!,'l@!wY'!#a-'!'Tx$B]!ws:!w<-!'nF$C!y7/p!,+3-f0O2SB^!wS+!sC&f0!wO,_O1SB`!x?55HQB_!xe/a!uT-!y9'`!z22O2SBb!xH-b!xH&b!xH,a!x71QB^!xH9pB012\Q!ve%7R!v;1!$>p$!s:21t!uX1QB]O3Q2>f!$Iv&!'#S$!$?V&f2!#e=+!sd/EO1!$MG$!$?N6f!w-0G!v8%cf!0&QB!sS&f4O2SBdO!$&[&Bd!$&[7SBe!t;&Bc!sc,!t1&SBf!v`2!$=_5gQ5Bp+01!+CW$SBg!s@+K!#O+$f!#Nk7!sY,!-pG'Lp!%$|&J!$=nF!zgAI!zg3!-a>$Bh!zj$6O2SBi!zj0I!-Au%B!#aC%SBkO1SBl!zm9k!zm/m!zm6l!zm6!#]<,B!#]<%B!#]<+Bm!zm3!#]<9!~r$!-qi-f3!u:&!+%M%!yd$Be!wt/!w]0Ac!wD16!xq'hf6!xi+o!yw6Bj!yf,j!$D$6Bp!$:00Bo!$3B-Bp!$:07!{O1!%Pg$Bqf7!{O+!$4+5!{Z5J!%1W%Br!tr,r!tr6!$9%&p!,%fC!z$JK!z$3!,%U%SBsO2f8O2SBt!z$0KO1f!$D<'SBuO1SBv!y}9u!y}/w!y}6v!y}6x!y}-x!y}&x!y},w!#Ao>!wY8LO1!,o;$!wVOM!,Og%By!wV,y!wV=!-y-/!tH+O!tH$<O2SBz!%0$,!s3$O!-x{+!&>B-!wb0P!wb3!#E$'f=O2SB{!w_0PO1!s=%|O1SB}O2SB~O1SC0O1QB~O!'1T$SC1!y,$!yR$Tp+01Sp+01R!yWJ!-Gh$!xZ5f0!xY-C2!xY5!sa%!x]5C3!x],C3!x]%C!'{c&2QC2!#;:=!&#~'bQ!u`%4!#?/+!uQRf0O2SC5!{'6!we-f>!'6$%!wf'Q!wf3Q!uv%6O1SC7O2f>O2SC8!wl0QO1!s=%!'vW$!'62&!v[,:!v[4!$+m,!}P$C;!vY%!$MP,C!$MP%C!$MP+C:!#>m?!vY%B|!vQQ!vAKC8f0!uT8=!uT/!u?'>!u?->!u?&>!u?,=!u?AOQB{QB|O!-xE$5WLEG1Q:!w3$Rf0!tc'C6fTfLp+01OQ3QQ7yQ!wh$H!v#%f>!y_$!#F~&U!-x46f@f:!-}9%!sy$O1SC?Q7{f>Q!,mo%y!xu,!u]-SC@!#H&%Mf>QC@O3SCAeSCBQCA!%c{_Z!t+%C!%c{2!$\K%!%aY3!%US$CD!$?E1CE!%c{5]!$?H5CF!+dw;!03-$!$?K0CG!$+:n;O!&1NS!%Oi+q!-hRT!-PB3!&1_-CH!-R-98rf7Q?\O4!,o>;7Q8s!-R_-!s=,p!'a4e!'r_%!&I{$S!'a=%8\O2SCIO3SCJ!&G0&CK!%MVC!t6?CI!-hH/SCL!suC8!%O[~!%O[66>O!&I/t?SCM!&I%<!-N\&yf5f2O2O3SCN!$DB$6!&I<$!%NU$8cQ8c!}9/!s+>!&2]PCO!$:G-nO!$:G/!+?q/!$::5!#=}'!-Mz'[fLf~!~=$!&2d~!&2d~!&2d6i397heq_opppB2139O2!$P1-p!%Gm$CPQ1!'>A7!$>&$!+%l$!%?0+CQ!%;7/S!%H'$CQp+01KQCPfkQ!/$f+T!t1&Rf?!'=W2Ae!#;Y$S!%;J,CR!tN5!0N1&!/$c-TQ!1_b%!%HA-5OQC8QC9!#>x$T!s['!#9t$8>Q!/$d-`!1Yo&!%Px+!/#&$?O2SCU!-'a$!/$Q0Q!/$L58E!sq&QCUQ!/$;8!vT$]Q7iQ8GQ8Hf?f?!#<3$f?O2O<SCVO<Q8J!tJ+W!-n,/?!#<>&QCUf?!,rV,!'Mi%!sB'Q!/#4'CX!u@&@O2SCYQ!/#+a!#<8%Z!#<h2]!#<h9^!#;e1000SC[!#<e5_!#<e6\!#<e;_!#<e6]!%yqzj!uT-!+{z+SC^!%esS!#=62!-KM1mQ3nO3SC_!--9'!--U3!05p162O3SC`!-L,$Ca!--q3!#>1G!1,w'{f8Q42O!1-C/!%,v&8Q45!+3]'!#=|;8Q40O4SCb!1/+59AO4SCcO!-L+t!&^WB!-fq'2Q4!$im$C!+,R'Ce!#?@F!sV-f!-,|YCd!-,|/SCgQ4Q!--#cCd!tm$J!%j'I!#@>E!-hx+!-|L&!&a5r!s+$^!-H>F!#5N%7!#Jf'0f7!#5M,7Q1|!#ZK$!sG+8Q1yf6f3O2SChO3Q1uf4f7O2SCiQ9L!%z&%67Q@5!#?oI!#?uT!-Gw/!#?~,!+TR$}O2SCjQ8gf]!s=/[!s0+!#@-ELfMfNp!#s&&_!&a<Q!-$9~!-$9qpB2139!#=K+1u!#Q=%?!#Q=$k!-|_'CU!-|_B8jQCk!#=0%!-|2Kk!#=h,CVO<SC!-{v&8mO<QCWQCXQ!#<FXCZQC[QC\Q!#:Wp!#:4B!},?!-{7P!#O$+qO!-zz9CH!s>$!-zMW46!-zM~!-zM5CfO7Q!-yYcCd!->8/SCm!#6N+!-vku!s+$c!s+$d!xOF!-vX%!#6K&!-8J$!-vJ&7f5!#6Y$67!-vJ+68!-vJ~12df!''T0!#e?$CjQ1tf]!#f9%n!#8V%]O2SCo!#670b!#67<!#6-/Y!#6%$+01a!-W+~!-W+~!-W+Dp!#6--!#4?SCQCEQCFQ!#]W~!#]W-!zV,!$nPT!&~ZCD!&zm+SCp!}:+?M!$n}[2Q@u!#P3%|Q1y!%L[%!$n|?!#Vu+!#=['!%[P'u!$n|~!$n|pp!#<u2t!#rP2R!#G|$qQCkO2SC!#wh$!sN&CqQCUO2SCs!s<%!-X5?CrQCs!-X5bCqQCq!#hk%CqO2!#>7%C!-u?+9=!#=T~!#=T~!'%m=!s%$!#PA:C`Q<kO3SCt!#Pk=p!#POQ!#=U/:Q41O4SCu!-uU'!s@,!s6&yQ1Mf:O2SCvf:!#g~-wO4SCx!-Xp;!sg'9W!s]1yO4!s71z!#QP;5!s6'z!sX1{!+]k5!t='4!t+0!#?]w!/7&A9D!#Q4/!#Q1<9_!soG!#Q4,|!#Q1i?c!#Q1I!sr@!'J=$!+M2L!#T`?UQ!'4A$CdO!-xR-4O2SC}!t0K!wv:!-Y';>O6SC~!'8~E!-X1~!-X1+CI!xX'D0!su,!vUH9D!vU%!vJ+SD1!#mi-!#Ugsei3:5__x1!%VF$!sS%!#F^0!#5SI!#F^$:!#F^%3f9!#V'%f;!s9'Q1|O3SD2!#V1,:Q?fO3QAZ!#:v+1f!%4>$f5!$-F$!#W$$!%lC%f<O2SD3f@O2QD3!s%&!sa%?Of;!sX%!#V\O!#VbZepB1!vN$!#H$2f0QCjQCnQ!#GT2!%&w<!-wf+2!$-/-!#@>+!#Vq&!&?E$!#VsF!#?N$!#Gk~!#Gk~!#Gk~!#Gkn!%qd0nO!%qd&[O!%qd~!%qdop!w8%1!%qj,QO!-vK,CTO2e!#EU3!#t>&!#EJ$D4!-vC$!sC4UO2SD5!-v`ED4QD5!-v`hRO1!s0-!-v`-R!#R=$!#Ef+!-v`$9T!#\<~!#\<~!#\<<!s%%!#E<4!/Xy+9U!#E5?9Vf9Q9X!-v6C41!-t9/D6!-u@2!/;^;!-u844!-u8-SD!-ug/O!-u8~!-u8?!#n=+D8!#D2<!#D{B!-v+%!#D2'D9!#D2F!#]W,!#@a:!-t1C!-sOE!#p`U!0w4$!-vc+!#B]/!-q9v!s+$!-q15!s+$d!{xK!-q728!#@3&:QAX!#?~$uf9!#?Y$t!%Fg$8!-q0+9M!-p~$!#?s$pf:O2f@O2Q!-pO~!-pO-!s+$d!#o=%!#_c+x!#`C$!#?Y5!#`/E!-p\,20O1!#`<&T!#`AO!#?T~!#?T~!#?T$!#:U-QO1QC?O!'1Z&!#Y<%T!s:-!-pyHVQA`!vf$!%0x21!-py9!s%+5<O1O1SD:O1SD;!%@4/D<!%@4+D<!%@4+D=!-q6]V!&VK$D>f!-]%/f@!1J=$SD!-b01!-py3D!-a~5!-po6!#]G'!-EH$!-8&%f@!uS$!sf%4uQ!-og-!0Rf1!}W$!s$%!~T$!-oRQW!$Y|%U!wY9!v{$O3SD@!-oR&DA!vnQ:s!va2AO1f3O3SDB!-iLADB!va5!-iL6!va+T!va0A!va1!-iG-:^!vaI!$Mf%!-K=@!$Sd5!$P1&SO1f@O2SDC!$YM75TQD?!$Mo2DD!$Sz4DC!$Sv4DE!$N&+D!%Qg$!s-$!$N&%DD!$YU<!x~?Y!x~&W!x~%!x\S!|L%Y!-k^5fCO1f5O3SDF!xfCF!xfRV!xf0C!xf=!${71!xf6!v8>Z!v8&!,VW12Q!|&+!u#&!-o%OZ!vI7DO1f6O3SDG!vI2!-nl2DG!vI5!-nb6!vI+W!vI0D!vI::BQ:h!vIA!|%&!-M8@!|%>WO1fDO2SDH!|%<G!|%4I!|%6H!|%6J!|%-J!|%&J!|%,!%s|=!xf6\!xf&Z!xf14!xf3!-oZP\!xf7FO1f8O3SDK!xf2!-oB2DK!|16s!xf>!-O7/fF!|1;wQ!$~h1!xf-!v85]!v8&[!v815QD@!-o7]]!-o75fGO1f9O3SDL!v82!-nz2DL!v86z!v8>!-Pp/fG!v8;|Q!%$i1!v8+!{p&!-P[@!{p>[O1fHO2SDM!{p;!u|+H!-oI/!{~,N!{~6M!{~6O!{~-O!{~&!%-{'QDN!{~<!xf1_!xf&]!xf17QD@!-o|/!-o=P`!xf%!-o:/fJO1f<O3SDP!xf2!-n}2DP!xf5!-n}6!xf+]!xf0J!xf:78Q!%%;1X!{v/!-n3Pa!-n35fKO1f=O3SDQ!uX2!-mv2DQ!uX6:!uX>^!uX0K!uX;<Q1Rfc!,2/3X!{D0!zh$!'Mr$!{DQ_O1fLO2SDR!{DDL!-nB/!{D,S!{D6R!{D6T!{D-T!{D&T!{D,S!{D<!-n6Pd!x4%!-n3/fNO1f@O3SD!-vo1!-mv3D!-ve5!-ml6!x4+a!x40N!x4;FQ1Rff!x4<!uVNe!-m^5fOO1fAO3SDV!uV2!+fS2!sG$!uV3n!uV>b!uV0O!uV;IQ1Rfg!uV9!zb&!-Fd@!zb>cO1fPO2SDW!zbDPO1!-m`,!zb,X!zb6W!zb6Y!zb-Y!zb&!%83'QDX!#@$<!x+Jg!x+%!-n8/fQO1!-n,4!-m{;fRO1!-mp8!-mf6!x7+e!x70R!x7;PQ1Rfj!x7:!t8,!-mQ:fSO1!-mF8!-m<6!tk+f!tk0S!#Fv:~Q1Rfk!tk7!yz&!-Ie@!yz>gO1fTO2SDZ!yzDTO1!-mT,!yz,[!yz6Z!yz6!0|7,D!0|7%D!0|7+D[!%&V>1<Q!-m};fUO1!-mr8!-mh6!wA+i!wA0V!#B?:aQ1Rfn!wA8!t6,!#;5>j!t60W!t6:!-m,$o!t65!xO&!--\$p+01l!xOQkO1fXO2SD]!xODXO1!-mV,!xO,^!xO6]!xO6!21Q,D_!xO&!21Q+D^!xOC?!vd>l!vd0Y!vd;@Q1Rfr!vd6!-m`3f[!%&J1n!%&J2!%91'f[O!-RL,nO1f[O2SD`O2SDaO3SDbO1Q!-m%,Da!$}\'[!tw%SDc!'M8&!tG%Da!-m%,!'440D!1R-$!-dR/f\O!-dJ/!-le820!-le6f\Q7{f\!%#%2oO!%#%/Dd!$'m'\QDdO3SDeeQDe!$i<^!,}q%Df!,'Y29!y#$!$i<32!/Ie$!$i<0Dg!,'Y5;!$i<5Dh!,'Y;!,}'$Di!$i?1Dj!$i?y!-A6&!uW4G!uW/SDk!$$:;CMQCOf0Q?W!s`&!,<d/!$]RGy!%,c$]!uw$!$v]~!$v]~!$v]6p!$vR+!{t%!-n89oO1f\!{t'g02N>p,!-+$^Gf]!#q[+fKf!+yb&;_Q!$wo/f^O!&Hu1K!%^,$Dlf2Q5pQ;aO2SDm!$xb';e!sg1!t4&1O1!so,SDn!$xN/P!&JF$DoQ!s?122!'?U$Dnp+01kQDop!%Az$!-Wx'^!,+r2!$x`%Dp!vq%!t}$!t&$qf2Q5rQ;hO2SDrO6!#3I1!$4m/O2SDs!#3I']QDsO3SDteSDuQDt!#3L_9!t+%v!#3L2:!|s-!~:0!|j$w!#3=5<!#3=6x!#3=;<!#4=1!sU$y!#3:zG!#3:9H!#3:0z!%3lS!$,24C`!$KH6!$,77!,mR,43!$tC4<o!,ma+0!,m8,SD{!%3,lFQ4cO3SD|!$E%I!-YuE!tJ@cQ4Y!/vL,D}!$FB]QO7SD~!$F&~!$F&&!'ni,!-[z$!$']y!2q/@!$cv$Q!$rq&!%Yv%uf5f8O2SE0Q!$&x$;O2SE1Q9KQ9K!'n3%67Q1t!+?bQ!}N'!$s:Sf!$s4,MO!$s4%E2!s8/[!s0+!#<[D!#7X%MO1fzfLfvp!#eO%2<!&G\~!&G\~!&G\6p!$&`$!#7xXDvQDwQDxQ!#6@p!#5f<Q;wQ!-]/3M!#6c$!s2'p+02>O!$CE~!$CEu!,sr?LQD=f!/h\1!&;R,!3S8&p!#?F$f^O2SE3O2!/#[91Q!$-S1E4!$-S+E4!$-S+E5!sh7!$/X'1Q!2&F$!sr16!sr-6!sr+!#P4/1!uB&!#U+$!&<}-!-^V$E3!#UH'uQ2:Q!uB%!sG$!/x~$!&HD$p,2WBO!%m//!&Cy31YQ;}!&G\+!&<S8pB!&GOCMQD@!/'[4!wH82O1f_O2SE7!wH+!w#$O3SE8!s7'6!s7&!2iT00!/'h+1!-Z~6E7!v72!%'a&<QAs!v0/SE:!v3>5pQ<4O3SE;!v6&SE!#F$%Q6VQ:5O3SE=!vG=!#Wc$25p+024p+023!#WcG!t{$!#WR@_!#Tl022!#Tl1!-X#$O1O2f_O2!sx$!#X$4E>!#X$4E7!#X$4E?!#X$+E?!#X$$E!$5_&2QE!&':=!y76OQD@fK!y7H4O1faO2SE@O2QE8Q!xs4K!xsA@!xs2!sm$!x^-!x;/7=O3SEA!x;7!u:5PQD@!/-c21!u:95O1fbO2SEB!u::L!u:/!&E<,!-aG$EB!u:2B!~@/2!&#i&!~@6!uS,mQ:CO3SEC!uS5!z`&9p+028p+027!#_EO26O1fcO2SED!zqDc!zq26!zq3!&:3'fcO2QED!zq8E!zq6D!zq6F!zq-F!zq&F!zq,E!#|BIRQD@!3+6%!s:+3!xW97O1fd!vr$!xT7N!$,i4!xT%!-bx08O1feO2SEG!xe2G!xe+;b!x^Cw!/qE$EH!x^61!-cF?9O1ffO2SEI!tM2I!z4/6!z4H|QB:O3SEJ!tT3!z2&=p+02<p+02;!z2Q:O1fgO2SEK!z2Dg!z22:!z23!0&@&2fgO2QEK!z28L!z26K!z26M!z2-M!z2&!'%~'QEL!z2<!&B7-!-dU1<O1fiO2SEN!wX2N!wX+B;!wQB78Q:^O3SEO!wQ4!tE,!-dq0=O1fjO2SEP!tE2P!xw/:!xwG7<QBGO3SEQ!tL1!xu&Ap!-3V'!xuQ>O1fkO2SE!$$QDk!xu2>!xu3!%iC'fkO2QER!xu8!$%#5E!$%#5E!$%#,E!$%#%E!$%#+ES!#lvA!-f$1?O1fl!sI$!wM-!sD+@O1fm!x8%!xz%H!wTCFQ:oO3SEU!wT2!t&5AO1fn!t&-!,f-$!x_FI!$9e2!-jt&Ep!-3Q'!xZQB!2OX$SEV!xZDo!xZ2B!xZ3!&E5'foO2QEV!xZ8W!xZ6V!xZ6X!xZ-X!xZ&X!xZ,W!xZ=!w21CO1fp!w21@!w2HPQ;0!w22!'Ki/!t/'EO1frO2SEYO!'Kv3!s:$1tQE!3%h-!#Eh0Y!vD$!wb8FO1fs!#7~$!'L-4!sK'GO1ftO2SEZ!t9&!#{h-Q!&3g0!%}d$!sa+IO1fv!&+f&E[!#<F0!&2Q6eQD@!'I2&E\!s=+!1{l+!#=66!'I2,p+0!s'%Mp+02!&'A;!1{o2!zH4x!zH2!&'P22!0-#'fxO!-,i,KO1fxO2SE]!zY8!#z,5E!#z,5E!#z,,E!#z,%E!#z,+E!&9c;112t!s+$!'FB3!to'H!&w4$SE`!x&+57!wP/!w<0E8!v{-!&&f%!sz+!&&S+!s9-O!&&YA!w+0z!w+2M!w+3!#<p'fz!w+/MO1fzO2SEaO2SEbO3SEc!w24d!w26!&><-SEeO1SEfO2SEgO1SEhO1QEg!w|&SEiQ!&'R&2Qp+02Pp+02OQ2UQ7h!&%[2f!wp$g!#|&&!t4,1SEjO1SEkO2SE!1|T+!sx3!zb2!vE/Ej!vZ9{!vZ2N!vZ3!'C''f{!vZ/NO1f{O2SEmO2SEnO3SEo!vZ2!vC0!1}9&E!&:%-SE!1}1$ErO3SE!1}1%E!1}1/E!{7-!z]'!+wK-_!vN$SEu!v3NE!1}+0ErO1QEk!1||AEe!w=]E!1||:QEoO1SEv!tM$!uC$!s6$w!tV>!}B,!t\]QEq!t]6Evf0O2Q!tL;!yT'Ec!xQ8QEeO!&'e,2!-6?%!06M%ef0fJfBfY!&'_%!|o-x!1|F%!{j0n!$+n'{!{e%yO2SEz!#k#&<Q;L!-3,,!%rx+i!%qm$E!,{>7!$+W-O!t/+|!t/%!z9$}O2SE~O!#yj+F0!t&'!sj6!{j&O2SF1O1SF2QF0g02OO!tu$!sZ%ZQF1!s`8QEyO2O!19~&1!0MZ%Q1Z!s:,y!}9,!|C/F!#`p&Mf{QF3O3SF4eSF5QF!1Z<$!sc%!ug6f|!t{%6QE~O!'%L$MQF6!v;9!%qB$|O2SF7O2SF8O2SF9O3!%$g,Q!#q9$!%$#-!s9+Q!1>Y$!tu%1f0O3!1>b0QF6QF!#|>&F6O2QE~QF9!%%Ja!$$>&P0!t$%!s1$O2QE}QF8!%&Ng!v:$!s0,!%&N,2!0;J$E|QF7!%`GT|O1!s^&!%w1E|f|!%w1%|O2O<O<OBSF:OB!%w7'!w}$;!%hg/|!yK'QF7f|!%hh,|!~e%!sB'Q!%w7'F<!xs&}O2SF=Q!%w7`2!3Q]$F>!$$S2!3Nx%!#~43!0&8$!$$b0F?!$$b5\!$$b5F@!$$b;\!s~2!sU$A!$$bzg!uT:h!tT/SFB!%wFY!s%%!%-w4!%w>'SFC!sE&!s/+3^QCa!%MR3!%MTP4O4SFD!1D'-!%Kp-FE!%/o-!%Kp1Cy!sR1FO!%wJ4Cu!sJ/!%/j'Cxf:QC{!%LL~!%LL@!%Il'!%vWY!%[4$!0}U+!%LIe!,[c%WQ!+`5%!/+0j`!+bXO!%{5Z!3{2,!1w~/Q9_!tCE!,\zr!%K9D4VQ<dO3!,_u+4V!/'p,D!4$m,!%KJ~p!%KA4!%K8V2!#8S,2!#8S$!%K3/3Q1yf9f6!#DY$uf7f:!sV%D3f>O2Q9g!s%$M!#?X'f7Q9iO2!s0%1ff8!0}4$!#WB,!s+G!%Jzg!$-\-mO!$-\%FG!#7/$p+01[O2SFH!sH/[!s0+!%zuF!sj$!#>7%mO1p,2P0!%K>%2>p!,G|I!$$u$!%2f~!%2f}O8QE{fNO6Q!2<k6E!&O^$FI!$E<;E!+/&$3eQEv!$OA+{O1QEnO3SFJ!s^,!2<q2!#KR+o!#KR9qO2O1SFK!t1'!#GD$!#@M^!,0K$FL!#@M2X!#=w9!#@}%M!#@P2N!#@P5Z!#@P6O!#@P;Z!#@P6P!'fmV!/jWT!'f&P_!#5SDQ1MQ8}Q!'eF&SFQQ6!'\2$!+o:%!$:j4127!#\/,p+029!'e',!$4:-!%O{~!%O{8!&AV%2:O2!z4[FLQFNQFOQ!xBV!#ElIe!zs:f!yp/!%TuC2!}&,fNO!%Tq~!%Tqy!4qw%!,UP&EzQ?[Q!#SO+tQ1zQE}O!%F[$zQF8!%TFB1zQ1z!#O{&z!#Q/'F:O<QF;QF<Q!#M^XF>QF?QF@Q!#Kop!#K=s!$M3+l!2C],!sM2!3R5$aQ3h!#5y$R!&Cp23iO3SFSQ3p!2DJ5!#KnO3zO4SFT!%p4+7f:QCwO4O4f2Q!%q95FD!%r`+!sX%1!#KP/!%pr/!%qC5FE!#Kcv!&C?B!#Iz$!%q1ECg!1Ihf!%p\$!$Pi+`O3SFU!#K<l!$PG+FV!suC!,iGD!%U#,!,gJ&!#Ha~!#HaT!#Z?%9!#HG'2!%l{'Q1tf9Q1!1F#,!sG$:!4Ae$5!#Hh&6!sc%t!%lx$!#Hq%?!#Hq-<h!#HRO!#HXpFGQ8g!#GW%!#H>Z!#H9+Q1z!#H7/Z!#H<J!#8k$!%S|~!%S|~!#:+%zO2eQEvQ!#GE$!#:5$K!#:a/1!,i3+!#g[-W!,hD-!#;&/fQE}!sQ0X!%hm-F8!sB0Y!%hlEFXQFY!#eDb!#<$&!x{,!y+,QQ1!%:c/!%hi/!#<V~!#<Vy!#3/D!#<\4!#;}'FS!&YS+<k!#`Y&!#<g5FRQ?~!#<>^;Q44O4!#a'-;!sH'yQ1Mf;O2f;!%hR0!%j,9!s^'Cv!sW1!s421!sc@!#=7'!s[-!sg23!sa@9W!,C3/!u12!#=[r9_Q!%j0>C~Q!%i[H!#=1N9CO3SFZ!#=1f9CQ4Y!t$&8vQCd!#bFh!s}&!#>0+[!sua]!,r2/SF\!#c@Y!&/d<?O6O!&/a~!&/a'!2#?Q!-@X%F!ux1!#@{$SF^!#bm~013:i3;5__x1!+aN$!sS%!&/?W!#c0'!&//&1f:!%n5&<!%n5'!s@$;!#A>$3O2SF_!#AA$4Q1yf:f<O!$jT':!#:i&f4!&/F4>O2fB!&/C4<gf;O2SF`!&/FY!#Ave3;!#A|-!s+$c!#B&$1t!#B&%|O2QFH!#B73b!#BAF!/[o-!#Ts'!#BD,fMfNfT!#BC'Q!#BCJ!#AA$!%oA~!%oA~!%oA$Ez!#b&-!%o@$!#BQ-fQFK!'Rx%NO2eO=!%jmFLQE5!/TG4!$fq=D:!$fl1Fa!$fl+Fa!$g`+Fb!%o5\2S!%\\5Q2:O1SFcf2O3SFd!%o6AF!1:v+!$g;9!1_W,Q!1_=0O!$3+$!%n^WMQE8!3^_4!vo%!vI$O3SFe!%n[&Ff!v<WT!v<4Fcf3O3SFg!%hyAFg!v4@5pQ:!v|$h!v7&SFi!'}00!v::!$7Z%Sp+02R!}P$!$=OY}!$=O1!'Dw22!'Dw+}O!$=O,PO1!$+?$jO!u7$k!$=L<Q1yQFj!#Hw-!$:b7FkO!$4N-Q1_!s9$!$9<0f!1^xCE8!+:V&!xZYV!xZ75O3SFl!xZCl!xZ/FiQ!1]h0!x73!u<>PQE8!+8122Q!{++!$Tn%!%m]N!y,$!uM46O3SFm!%mYAFm!uM3D!uM=!zV&W!vh$p+02U!zVYp!'a3%!zY/T!zY3!$XY'!sT%!z\-T!,&=$BO2SFn!z_%o!z_Bn!z_Eo!z_5o!z_7!1]n7E8!+5p24!x@3!%m7O2Y!x@78O3SFp!%m3AFp!x@3K!x@7!u<5SQE8!+4t25QFe!%l;\2Z!%l;3Fcf9O3SFq!%l7AFq!u<3P!u<5!zN&!yE$Z!vT%!zN\F!zN2X!zN3X!zN/F!zN/X!zN%FO2SFr!zN%s!zNBr!zNEs!zN5s!zN6!x21UQE8!+3M27QFe!%k_\2]!%k_3Fcf<O3SFt!%k[AFt!x23X!x26!%jfR2^!%jf3Fcf=O3SFu!%jbA!sG$!t_0_!t_3!yi&_!t7$!uu%!yi\J!yi2\!yi3\!yi/J!yi/!,8P%JO2SFv!yi%w!yiBv!yiEw!yi5w!yi6!%j/O2a!%j/3F!1Y,$Fx!%j'AFx!wU3i!wU4!tWNb!%i03FcfAO3SFy!%i+AFy!tW3!1VD/!y++c!t5$!uk%!y+\N!y+2`!y+3`!y+/N!y+/`!y+%NO2SFz!y+%{!y+Bz!y+E{!y+5{!y+6!wMKd!%hQ3Fc!%hMKFc!%hI/!wT&!#Jm1!sl-{!sl;E!sl4!1TV0!x@&gp+02fp+02e!x@]R!x@2d!x@3d!x@/R!x@/d!x@%RO2SF|!x@%}!x@B|!x@E}!x@5}!x@7!$Xs$4!vb;G!vb58!vb0!$Z+-!uw/g!uw3g!uw/U!uw/g!uw%UO2SF~O2SG0!$Yj&p!1]@&O2SG!$]`,kp+02jp+02i!wy]V!wy2h!u$3h!u$/V!u$/!//5%VO2SG2O2SG3O3SG4!w|AG2!w|7SG5!x#&FWQ1_QG4!wl3pB!$cN0G0O1SG6!v+N!t1+1f!wp&G3!w%/!%kX%SG!%77-!$ck9!%f\1Fc!v~,!v{/UO1QG0O3SG8!{,=~!s7-SG9O2SG:O3O!%eT,<E!$`L,f!0`U%QG!'eR%FcO1SG;O2SG<!$>X%FcQ!sj$!$>Q&1RfE!'T-$!{G-G!/Wm%!uC,G4O!1L>0G!$aV$G=!|#0ff0QG;!v0&!%fu'QG7!$?~'!yo'G3!tS-<E!sl1QG7!sm-!%hL-p!1a6&!t[0H!t[&>!sm2!$_n'j!+'B%Ek!tj3!sw$Q7{!s-%!$af1i!#3&/SG!'SR'!sT%G?O3SG@eQG@!$AH^3!y]$!$AE13!15Y93!15Y5!$A?435!1NWL3!,@f$GA!$A?0!$;xy3@!uN:A!uN/!%h[C!$KZ&3FO!'`F-3!12F'!s0%!$&/Dp+024fLp!#Ta%35!%hm~!%hm~!%hmG!}e3!|0,i!#7X$W!|30!}0&Ek!||,!-$51!sh-k!sh%Y!#5p%!~`1!w>+7{!wJ-!||1j!||2B!||/XQGBO3SGCeQGC!||`3!||74!zT-!{p0!|m96!|mN!0vQ$GD!|m~!|m-A!|m:B!|mH1!$L8V!$Kn,!3l3DQ1MQ24!3k|1!$KK-!$KF+!+yYASG!{v%!|x~!|x_!#:&>!{7$O!#@}1!%rx$Olp,!%rx^E!#Bc+!}G,SGFfIf=!$x++g!/x:%!$x%0!s_'l!s_%ZO2SGG!}}+Yf[Q@Ef4!%qj2Fh!#A:%!%qK3!#iE0SGH!~//YQGHO3SGIeQGI!~/`4!~/7!1iE-GD!~/D7!~/N7!#<p1!~+~B!~+:C!~+G!$#KA!$5'2SQ!3QF6GJ!$5+=<m!0s9+!33R/<of3Q!'f5$SGK!'Hfc!$GJ-V!$k]iV!$1<+!0m3&GL!t$nF!srJ!%qHD!&y<]!-P9O!$0yrJ!vZYDQ!wN-!sS?GLQ!/]Y6!$1Ty!$KTI!$K>$!'gw$!%3q%uf1Q!-+R$u!&w}$QE1!'Xv$1uf5!-Pi&!/Js0!'hb$!0r2$GM!~b%GM!/^#V!#<S'!s+$!'hZW!%ns+3H!#4?'o!s5&!#HL-!0Mt'!s0%!$0:;p+026!sx,!#8s'fLfop!/^;%37p+039!'YnQ!$^n~!$^nk{Q!$^q$GF!xG&F!-7P&OC!,4e?FbfF!#nv00Q;z!s:&!#t&%!%nV31yQGG!+cS+4uQ;~Q!,2E6!{G$!%mg@KQFefG!tQ3<0!s:&!tQ5!1Hp+y!$6N+p!$s=%GN!te0!1Hs-!4Z76!$+$030p+02!yE$n!#]z\!&Ap12m!#]z2!,2Z'!u'&QGNO!%J$4!#]`2N!#]`6!#\R1!t+&!#W~+!&B?%!sr0_!tR0!#DV%!%l<:MQFe!%rM4<!%qV&SGO!wgGo!wg%]O2!wd3!%pm0SGP!t`%!tW5NQFe!1vf21Q<0!1vX+!%j~7!tT-30!tT%^!tT5!y:&mQ!4[X7!y2%4p+033p+032!y2]!%r6131!y2231!y2/_O!#d-+31!u4%_O2SGQ!yFFQ!yFI31!yF/_!yF:!tf,!yF-!$0,2Fe!%pB23Q<!%og1!%j97!uY'3!uY%a!wg<wQ!,+56Q!%ik;!t#'4!t#%b!t#<|Q!4[E5!xf%8!#9/'6!xf]!%p'135!xf35!xf/c!xf/5!u2%cO2SGR!xfFR!xfJ5!xf/c!xf;5!xf6!%iE8!t~'7!t~%e!w2;78Q!,%B4!sw-?!sw38!sw%f!sw<<!'0'2!%bn%3<p+03;p+03:!x%]!%mz139!x%39!x%/g!x%/9!u0%gO2SGS!x%FS!x%J9!x%/g!x%;9!x%6!w&&B!w&3:!tx%h!w&<F!'&d2SQ!1OQbV!tv&<O1!uT0!251$1j!uJ0SGT!1OZ0Z!#kf%!-[m3!#Xm43=!sx%k!sx2!0Q~%!#W0$SGW!%Ot4GTO2O1SGXQG!#l7$<QGXO2QGUfAO6Q:mQ!1N|0Z!1L,$GY!tc3_!tU&!t>/Z!s^,x!s^&[Q!s<-p+01X!s?&\!s?22@!s?&]!s?3\!s?&^!s?23>!1O/$GZ!|b$QG^p+02W!1N:&G]!v@$!1N32!&Lk$O2O6QG\f~Q<LQ!1Nw%G[fg!sT3!%2v$!sE%YfE!sE3!#Zt,<SQ<T!#Z|3!xy$!wh/_O!#Z|,jQG_O3SG`eSGaQG`!#[#_!/|$$Gb!#[&2!&WA93!&WA/!s+%SGc!#[<5H!%2M5Gd!#[?;H!s~2!sU$e!#[BzS!uT:T!tT/SGf!&M[V1!#[H6!$~u'FRO3SGg!#[V+SGh!/}O0!#[Q4FT!+0H/!$h|&Cxf:Q!%Jx7FD!$}|%!$~;5Cu!$g^$SGi!#\&k<p!%DF$!#Z4H!1OdD!3ehb!1Od,<pQ!1OVp!%JL'SGj!u`D!0#P~!0#P'!'mg-!#[^8!1NLN<d!x:/SGk!#[B4!%#~~!$eQE!#[M%!$d{$tf8!&PJ${Q9gf<O2SG!0#K&3Q1f!$eT$4!%Hr&!~c$!%<a%!sR$m!$e'+D3!sk$K!%$]%fQ1ff:!'mU&O!#[aX!#4z&!%$1_!#}%-Y!#[[%SGn!s8/[!s0+!,qc?!#9I&p+02G!#>R%!&}]$!s0&fLp+03Fp+03Hp+03Kp+03Mp!0$,M!%$N-!#[w~!#[wj!#<0XGbQGcQGdQ!#:Ap!#9g[!1NzM9!%]n$Go!${i-!'f,-Gp!#n2$Y!'e~=!ss,!#nR%\!'enT!$woN5z!#7iK!$vKD!+Rp,!$sx&!'bow!#4xAu!#iA$7f1O2O!$r\&1!'b9'!&^5'9K!sB%Q!1ND$f9!#48K!'b>[f0Q!#3f0b!s0+!$qZG!#3f1p!+R8%3=!#3_$!&^&~!&^&~!&^&;!1NUDW!#ap26J!s:&!#am4!1NU3GV!#MO,!#Qz$3Q!1MmRX!tP4Y!2+?0!1IOB!#PS&>!x?%l!#Sq6>!to/!1M#53!xu$@p+03?!#W0\l!#W01!&@523!&@5'!tw'!#U6'!u3,SGq!#W0Eq!#W0I>!#W0-l!#W0:!tf+O!#W0,!1NH:Z!ww6!s:%SGr!wzR@!um%n!tc7@!wz/!1N1@!'RH11Q6Y!-a$+1!1N1E!t^'A!t^%o!t^7A!t^/!1Mr,3Ep+03Dp+03C!yR\20!yR2!&A,23B!yR-20!yR/B!#5/$0O2SGs!yRFs!yRJB!yR-20!yR;B!yR6!wi1DQ<0f!'QK13Q6Y!s:&!#hG4!1N_7!td'D!ud%2!tZ7!1MN-!1NHM!t%'E!t%%3!t%7E!t%/!1N1'3Ip!#Ei&G!xj]4!xj2F!xj3F!xj/4!xj/!2J|%4O2SGt!xjFt!xjJF!xj/4!xj;F!xj6!1O,C!t1'H!u1%6!t#7!1Ms-!1NeE!sy'I!sy%7!sy7I!sy/!1NN%3Mp+03Lp+03K!x,]8!x,2J!x,3J!x,/8!x,/J!u#%8O2SGu!x,Fu!x,JJ!x,/8!x,;J!x,6!w+&B!w+>K!u'%9!sy7K!w+/:!/Pj$3Pp+03Of=p+03NfgQ!1O-1!vy>;!vy2!&DK23M!vy/;!vy/!&uu%;O2SGvO2SGwO3SGx!w#B!$l[-SGyO2SGzO3SG{!w0;M!w0/!5vR$G|!v87!tx&SG}O2SG~!/S^33O!/S^$3!&c40p!$$/$B!s@,SH0!#6E'=!1b;+SH!uf$\!t#&!sK,p+02Q!'aQ$!sh+2Q!sT%5!sT'2!sT-1iQD@p+01!5r9$SH3!sT%!1Q%'H3!sT/JQE8!sT/4QH1fr!sQ'!-j9+kQFe!tz+5QH1fc!sK'!#8f+N!1dp,H1!1P\0O6Q=Kf[!$jOJ3!3SW%H6fgQ1PQG{O1O:SH7eQ!s&'!spE!sc+~O!1Oe'M!xY$Q1!10N/!2{t&!1O[9!yE'N!,L9%H8!y85!&H{%SH9!1Oa,\!&@Q5!z@4!{c'!zz-H:!z6/SH;O!1Q\3!tzFp+02<O2SH<!t&0=!u$3>!1QcE5RQH;O1SH?!$iu$!1Qh&G|!$_1$2;!#n+2MO!#n+/H!,Hu'!sT%H@O3SHAeSHBQH!,Hx_3V!t/%!,Hx23!5@093!5@0/!s+%SHD!#n+5Y!#n+5HE!#n+;Y!s~2!sU$F!#n+zd!uT:e!tT/SHG!$_@Lj!#a=&HH!s8/[!s0+!$_CHX!#`~$;!v1$!$_C~!$_C~!$_C>SHI!$UL'!1Z04QG}!/bQ%HJeQ!s&'!sT<=SQG~O1SHK!/bQ-!$sF&Gz!&S#%SHLQ=!$sb0GwO1QG|O2SHM!#4~+!1Z92f0!sf&!/\t%!#4F,!#5a2!1Zt3H8!sb&O!sb5!xj,!sf><!#6,$P!se4<Q!1[K;H=!sT-YSH!,D%+!,Cl$2SHRQ!s<,!s_-:!#4}$SQHQ!#4t%HSO2QHRfRO6Q=ZQ!1Zw%Q=`O6QEk!$by/!#45XHCQHDQHEQ!~FqHGQ!$^&~!$^&ZSHT!#8A$!{g/!1W[2HM!yK&U!x6%e!zj$xO1SHV!$rs-2;O1QGwO3SHW!st>V!st&X!st+!sO6HL!t:/{O1SHY!t:&EjQGzO3SHZ!t3;g!}7&[!sj'!|s&b!}4$SH\Q!1Wy'!1Wo7!#F2&!#<`-!&g9-SH!'SZ,SH_!zx,GyO1SH`QH_!zn'`O2Q=nfBO6Q=pQ!1W~0H`O3SHaeQHa!1Wy0H\!ur&b!ur&bQ!1Wt$!ur+c!sn/1Z!sP$!uj$d!uh0i!uh&eQ!1W7%!s:%wO1SHf!s:'<Q!1WA@!#?>&!uh,g!}x/=xO2SHhQ!s<-!#E^$!s?%i!s?3i!s?&j!s?22Q!s?&k!s?3m!s?&l!s?23O!/lw$H!#S&$QHlp+02h!/l}&Hk!x+$!1V62!'V_%H!/fV$Hjp+01PQ=xQ!1WJ%Hifx!sZ3!&<p%H!1E_$HhfV!sH3!$0{,={Q>5O6Q>6Q!1WA;Hf!{F+i!|Z&oQ!1Vh$!|Z3p!si;o!|O1!sD2e!t//!y[$q!t/&!y[+r!t$:1i!yc&s!|O2l!ye&tQ!1WA%!s:%!ye$u!s:'<Q!1WK8!y]$!y[-v!y[/>>O2SHwQ!s<-!y[%!s?%x!s?3i!s?&y!s?22Q!s?&z!s?3m!s?&{!s?23O!/q6$Hvp+03EQH{!y[%!/q<%Hz!y[%!1V@1!y['!/kB$Hy!y[%>>Q!1WT%Hxfx!sZ3!y['!1GY$HwfV!sH3!y[->@Q>IO6Q>JQ!1WK3Hu!xH&l!yQ&~Q!1V|$!yQ2I0!s_3~!yG0!s:%t!ss,{O1SI1!ss&!y='I2!sl21l!y5%I!#@m0o!y3%I4Q>S!s:-wO1SI5!s:'<Q!1WK8!y32I6!y30RO2SI7Q!s<-!y3&!s?$8!s?3i!s?&9!s?22Q!s?&:!s?3m!s?&;!s?23O!/u9$I6p+03DQI;!y3&!/u?$I:!y3&!1V@0!y3&I<!x8$I9!y3&RQ!1WT%I8fx!sZ3!y3&I=!sH%7fV!sH3!y3/TQ>]O6Q>^Q!1WK3I5!x>&o!y3%I>Q!1V|$!y33?!s_3>!y30!s:%4!ss,!y3$@!ss&!y3+A!sl21o!y3&B!y3,<Q!1WY53Q!/wJ0IC!xa0eO2SIDQ!s<-!xa&!s?$E!s?3i!s?&F!s?22!t4%SIG!s?3m!s?&H!s?23!1UT$QICp+03CQI!%;?%!/xo%IG!xa&!1VN0!xa'!&Na$IF!xa&eQ!1Wb%IEfx!sZ3!xa'J!sH%DfV!sH3!xa/fQ>oO6Q>pQ!1WY53!1[F$O3SIKeQ!s&/!wF&u!wF8!/yy-IL!wF0tO2SIMQ!s<-!wF&!s?$N!s?3i!s?&O!s?22!t4%SIP!s?3m!s?&Q!s?23!1U9$QILp+03BQIQ!wF&!/{F$IP!wF&!1V30!wF'!$GS$IO!wF&tQ!1WG%INfx!sZ3!wF'!,gb$IMfV!sH3!wF/uQ>~O6Q?0Q!1W>53!1['$O3SITeQ!s&/5oQ1MQH\Q?4!#KX~!#KXW!$ykj?5!'l+<!$y1a!+nz$!&'<'SIU!$B:_!$2N$!5:=+I!&AJC!$x&_gO7SI!&U;C!4cf~!4cf+!1Con!5&V$SIX!vf+Y!sdAIX!$x6~!$x6^1!$x6$2!}s%Z!-AV$96O2SI[Q<r!&&G$!-Ak$!$x3%h!1D'81y!4c2%I\f:O2SI]!#`[$I]!$xA~!$xAH!,nH$!#a;K!$CO7X!sr,!&f0$Rp+03Yp+03!sq$^!$x5~!$x5~!$x5C1|QGy!x;%Gy!01-&I^eQI^!/}I,H\!sI%H\!01&'HbQH!1?M/H!1?M%Hd!1WU1HLQ!1UL&f!#lj9!#u,+<!#y7:!#ln&I_Q!1X8'!#wt=<!#wt1!'9e2!#UN'2!sT%2QH]O2SI`O3SIa!#w`=H^O2SIbO3SIcO1SId!1X91H\Q!1Xp1Ib!#dD&IeQI_!1Xk3!#d>$!sX%HNQI_QH^!sI1p!#d$&!sK&OQH9!sK4!#ci/!sO&PQH>!sO/!#=;~!#=;pQ!#50;!s%$!#=>%!3+S&Gh!&E~7!$Z=a!,,2%!$Z='C!$GgK!1ZHD!$Z=a!,L%%!$Z=&!1Z:M!$Yh~!$Yhp!#=IKF]Q9DO3SIf!%6VGIfQ4YQF]!#=F;!$Z:~!$Z:J1!#<b$!$0H%t!3UW$Q!$Z6'6!$Z6'3!$Z6'!$Z#4!#=V'!&@-$SIg!#=M%gQF`O!$Z,~!$Z,D!#=G:!1ZtD3!%SO-!#=T%g!#=T-3W!#=T'\!#=T%!$Ys~!$Ys~!$YsD!#88%:QH?QGyO4eQEkQ!#o`/!sH&UQG}!sH&HVQHW!s@,X!s@,!s8&LQG}QH\!sR$!#=~%HYQHZ!sZ,[QHKQHd!1[C+H!04w$!1[C5I!7$l&2!#:M/I!6@<$!zd+lQIbO1SIh!zb&hQ!1[9-!t4'u!t4<a!t495!t44`O1SIi!t4&iQ!1\G13=!#@a,u!#@a%u!t6&I5!t1%eQI>QI?O6QH~Q!#bh$!sZ+!,s?$QH~!sZ'>!sZ'!sJ,t!sJ&t!sJ'4!s~+@QIAO6QI1Q!#bz$!sZ'I3!u$&3!sZ'B!sZ'!vn+?V!ul,?Vp+03!1^d,I!8l`%I5!1[M'!u;'!sJ,>!sJ&>!sJ+!sB,4!sB&4!sf,!t{&!sJ,B!sJ&B!1\Y1HeQ?Y!s2'fQ?!}S$!1^:,HfO2Q1tQHf!0CZ'HoQ!#m5$!sJ+o!sJ&o!sJ+!sB,!/^C$QHe!sf,qQ!#ls$!sJ+s!sJ&s!1\Y1HLQ!1\F'!$$'%tQ1zQH!1N$1!#Be'!sE&O!z&2!$#J/!sI%P!sI+!#BY~!#BY~!#BY0!#Xn4!&b1'!$wK%l!&wd0cO2!-<7$Ij!&bP/!-SDE9V!$wY1!5C$5Gof9Q9\!1]4R!$w<K4F!$w<N!#C9C!%S>M!&t^D!5{FD!#C-f!#BdE!5a;K!#Cz,Gk!#BR~!#BR$!#BLD!%R++7f3!#BI$uf4f8O2SIkQ60QGl!#X_&KQ9g!%Qo$F`!#X>~!#X>,e!#AcC!#X+Kg!#B>+!$:N,!#A^%!#AK<!%hz&!#X4~!#X4~9!#AC3!#7>%UO2!#A=+!s:&XO!,_C'HL!sF$!#A%%!s:&[!#Wy21!&v<%IdO!1_}5!#U_$!sJ$QIef!1`I7!#9d+fQHNQH^!sK6!#9l/fQHO!sM9!#9t3fQHP!sQ4!#9|~!#9|m!}_3!%qk2!#8K$?af1Q@0O4SIl!+Wi`!1a0'!,rE2!#5$+!sfEF]!#9'&!#go$D!5p?$9CO3!s|2!#5CZ!v53!z?&f3!,XY&t!#_?%!-0U$!#f8%4!0eu&!,qr$!#4?Ff!0VQ+!#N+>p+03N!0eQ~!0eQpp!~q=fQHU!#d7%N!~y3fQHX!sB/!s:&L!#dD%!sV%!#M<1!sJ&[!#dD%!1aj%3<4Hfr!xM$3<i3=2G!&ok$=!0R;D>3HK!s_%>!sSE?4Hms!sT%?!0RCD@2R!sR%@!0RCB!sX$gi3A3E!zi%3A!0SpGj!sLH!1c`C!s+$l!0T8DB3D!1`#$3B!s+5!&;:%!&;5$!#|l$!$d|OG8!#gC=G9!$cp'SIm!#ib+G!&B&/G6!#hH$!s$$!1HF&G8O1SInQ!1HD%`p!&;K,O6Q1g!sH&o!&8y/!sH-!uNJ!te/Io!te/In!te2!w6$n!xV$B!y]EC3HM!0Zv$C!x]Hp!sLH!1gND3D2m!tF%D!y1?!sx+!1gtD3E2f2!yD$E!$MN2!%~@1MO!$[</IpO!&yh&zQIpO3SIqeSIrQIq!'Ui_!$[9$Is!'Ui2!$[992!6tC0It!s/'u!'Ui5!$[<6I!7~C0!'VZ/!sF$w!'P>z!$[,92!$[,0IxQ!&/C~!&/C]EfQ?sQEeQ!xcYIsQIuQIvQ!w$qIx!$/5hGg!#UE3nQIjO3SIy!#U2>!$/ND!$-yD!$-LD!'20D!$-nD!$-OE!-9b~!-9b+!-=MK!$-yD!$->H!1c&/!#TJ~!$-@IIZQI[QIk!&#3-4!$$/'z!#TE0!#oQ,G!+t`$I{!#3N$I{!1PnV!s+/!$,~i2!4zP$I|Q!$hP&2!$hP'I}!s8/[!s0+!#U5G1X!t/,fLfQp+!3eL%Yp+02[!#U4O!#59$!&I0~!&I0t!#A-$!+9M$p!3K9%!#CVAEgO3SI~!${n-ElQE!1d=6I~O1!#Br%!s_&!#Bk$!s>$!$_Z'!s>&!tYJEi!#Ba&gQEiO!+Fm$!,Ez$!tM0!+H~$EgO2Q!1d3$Eg!#9N~!#9N91!'l+x!#5Z@!&8r$!1pX,2rO1!#e^K!&H@,!1^d&!&HDDFQ!&49$3FO2!0SS%@4!$:|$!#3H=!'m948!|g+!&H{-!tC%!'mC~!'mC;!#5s$!'mF%!$5n-!+MF,!1Zy8E!#w2%Eh!1Zy?t!s+$Vi3F3Hw2pB013F!1Zy&E!/bK-Q!'4M$E[!+N?<9!+N?4!$hA&2LO1fyO2SJ0!+NJ,!s3$O2g02Q=!}4,fI!}6$!0i?$Ed!%-@32!%-@%2!%-@31!%-@%!s@&SJ1!tm+IQE9!3om%SJ2p+01!%-@&!sK,p+01!%-@%!sh+3QJ2ft!sQ'!%,g'fhQD@!3py&J2f`f2!3VI%A!3VI^IO<SJ4eQ!s&-fX!&q0K!%,_%J5fdQ1PQEcO1O:SJ6eQ!s&'!spE!sc+d!%,_$ExQ1!+Gs-!#SB'3SJ7eQ!s&'!sJ%=S!s^$SJ!&fv+!$xt1Eb!+G9'zO1O1SJ9O2SJ:Q;!4F[$Mf!+HM,!,D_82!%-Z&J;!$l',!$wS&1Rfh!$vz$J<!$Uq-F!$Ug+J!&P;'!t'6!+T]&J>O2O1SJ?QJ=Q!$oY$J?O2QJ<fMO6!1]p'!+$I%J9Q7{fz!#JX~!#JXn!%&/'!#@KK!#SK+!%%u+1!%%u$!#@?&!%%u~!%%u~!%%u>J@!$X`'!&aS4!yF'Q!{&%A!zL%SJBeQJB!1cA8J:!$n{'g!}V$SJC!+-U+zO1QEbO3SJD!tE;g!|o&E!$o#1b!|h$SJF!|L,1RfJ!3Qm6!1gt'!1bp$Ea!u+%GeQJ!1c31JF!tz&b!tz&H!$wT%!tz0!$|O+!1ci'!tr%J!tp0i!tp&K!tp2!3Ms$y!}}7=xO2SJL!}}/!$wi22!$wi2JM!sh+!#7u$!sk%NQ!s?2!$vy%JO!s?22!$vy%JMp+02FQJOp+01!$vy'JNf{Q=xQ!$vc%JLfO!$v`,!1e4&!$vM%!v4&KQ=|O3SJPeQJP!1do8J!+3J'1i!w2&Q!$v4'!w2-R!s|/!$u/0!w:%S!y-2l!w<&T!w<2>!3Ml4!w@/>>O2SJ!&/93l!w8'!w6-!1d$0!$tT%JWQ!s?2!$tT%JX!s?22!$tT%JVp+02EQJX!w6%!$tT%JWf{Q>>Q!$t>%JUfO!$t;,!1f~&!$t$%!v8&QQ>AO3SJYeQJY!1fk0J!1fc%1l!w+&Z!$sg'!w+-[!sr/!$rv$!v|%\!vz0o!vz&]!vz3R!vzARO2SJ^!vz3o!vz6_!vz3!sa$`Q!s?2!$rC%Ja!s?22!$rC%J_p+02DQJa!vz&!$rC$J`f{Q>RQ!$r,%J^fO!$r&,!1hp&!$qo%!v-&WQ>UO3SJbeQJb!1h]0J]!vz&o!vz&c!$qV'!vz-d!sr/!$pe$!vz%e!vz,!vG'eO2SJ!$po/IG!v;,g!v;3!sU$hQ!s?2!$ou%Ji!s?,>rQJgp+02CQJ!,qC%!$ok%Jhf{Q>eQ!$oU%JffO!$oR,!1ip&!$o?%!u=&^Q>gO3SJjeQ!s&/!u?/tO2SJk!u?0P!u?,l!u?3!sU$mQ!s?2!$mn%Jn!s?,?2QJ!}J$BQJn!u?&!$md$Jmf{Q>tQ!$mN%JkfO!$mK,!1j@&!$m8%!u?&dQ>vO3SJoeQ!s&/!{T%JFQ?4!#dH~!#dH~!#dH1!&fv,!,XNa!$U|$!,X@'SJp!#R=B!2G\D!,WnD!#d9O!3@C+!$h[~!$h[CChO3SJq!&a^$1O2SJrQE0QE1Q!#aF-!$D{+\O2SJsQ1uQI\!$h6~!$h6<I|!#GEb!#`j-p!-Z^%!#`mI!$h#~!$h#~!$h#'Ea!#V}%a!#fv&JteQJt!$I-,J!&aY%J!&aY'QJHQ!#D~$!sJ+J!sJ&J!$h#1J:Q!$h#-!#QS%1b!+u3$Ju!$dN1!#G?$!$Qv$Ez!sV'!$ee2!#Q3$!sL%J;!s|+Em!sM+!#OG~!#OGn!}6+!/>Hr!4Sz:!$`U\!&owH!$7M%LQ9!$6O%!+dT,!#5/N!#4H,tQ!1tl$!#nA,|O!$6G'|Q96!$69&!#3V:f0Q22!~I3M!/?n~!/?nw!{W&>!{W,aO4eQJ9QJ@!$[<'JA!sE0SJveQJv!$[|&J:!sD+JF!sc$!~$&JCQJD!sk,EQJ8QJJ!$\%+!#K`%!$Zs5E!8?}&!$@y0!#H=%!wy+lQEnO1SJw!#3/%w!$Zs22!$Zs,!3rs+!$$7$!s5'!$$>/M!tF'SJxeQJx!#4a-!1v'%J!1v'&J]!sQ%eQJcQJdO6QJZQ!#J_$!sZ+!$v>%J\!sZ'!&R&%!uy+]!$ZO$!3:5/!tX,QE!tY$yeQJy!tY/!$|u%J]!$Ye'!tQ'!sJ,e!sJ&e!$Z11JK!$Y}$!399/!3|\+!s8$!s5'!1w6&JzeQJz!tP/K!sP%JK!$YJ'JQQ!#QZ$!sJ+S!sJ&S!$Yn1J:!$Yn'f!+?5'zQJ;!x]+!#EB~!#EBpQ!#A3;!$&d,Ct!$XLO9Q9[!$XG?!s1%D6!-}p1!&>`4Gp!&>NiTQ!+N>K!+Mif!$X1,!+Mi+!$V#~!$V#F4O2O3QE0!$Uv21t!+nV%!#Eu~!$Um/!#Ercg!sY+z!#fF,!3_G%!#EpD!#:w$!#;'~!#;'p!#:l&!#3n%AO2SJ{eQJ{!$UN&J:O2e!#:N'!s:&E!#EH21!$UN%JuO!$T65!#eV%tQ1fQEz!$UN7!#5D+fQJ;QEm!sJ1!#E7~!#E7n?dQ!32V0j!yo4p+02N!32Q~!32Qpp!y>5fQJA!#L8%NO2SJ|eQJ|!$Ok&J:!#L0%N!#L$-!yV/fQJE!#L0%!2$19!#|l%p!#|e'!2$1<if?O!$Eo$!2$'%!sa$si3G2C!$O%$G!$G{G!31ND3H3HK4!sy$H!syHt!$N{G!300C!s+$!3/u/2!yZ$0p+01!12Q?!#59'D!0dE85TQDb!$Ny1SJ!+W6-!-L^&!0dM5J~!$1h+J!94C$!s-$!sG%QJ}!,QW8SK0eQK0!#9Z$!30ko!s+$y!sLHz!sLH{!x-H|!$MxG}!xTH~QB}Q?sQB|!$Ml11PO!$Ml/K!$,P%1Mf=QK1O3SK2eSK3QK2!$Ml^!-t?$SK4!0672!,=~91!,=~6K5!$Mi41!,=~6K6!$Mi/C!'X=1SK7!$Miy1!,=o91!,=o0K8!#dw~!#dw&!#dJ~!#dJZv!#dJ~!#dJCJqQ!#d4:!#d%'!$F?[!$F9i1m!|8%9!$F9'1!,4Y'K:!s8/[!s0+!+k1EZ!t+,fLfVf}!|J$p+01!%ME~!%ME~!%ME=O2!3%`'!0]m$p+01Q!#:oGC4O!,m_B=!0e,%SK;!#;%2K<!#;%4C4!#;%4K=!#;%+K=!#;%$K!5$q+K<!#;%8eQ1bQK;O1!$+E+!t['!ug\1bQC1O1SK>!uo8C1!uU/?!uU5K>!uU6!2/[,K!2/[%K!2/[+K?!-:&0O!$HS1B~!$HS'B~Q!#9rXK4QK5QK6Q!#8:p!#7`[!%1B49>!+l@962Q64!+l@K|!0F$72!0F$6!0Ek7!#W}%!:Mg/!#WfH!0\8a!$K=$!7J@K!0C?D!%dO^!8+I/!3'j+!#:D~!#:D;!0\%$1f7O2QCi!$Z1-:Q1xO2SKAO2!-OI/1!&}{+8O2Q1uf8!#:f~!#:f<K9Q!#:B0b!#:LY!#:B~!#:B~!#:BL!w~2!3zq$f=!$P'9C0!#E,$C0!$P'-i3I3Hk!#Q[$!u,%!#J2$!#R>$I!#J8'!#6l$!#K+/!2L6'!2S{3!tE$!w~$F!32x$Q!1%<%f!1&w;!3&h$I!$PZ3fQBq!sr&!1%U$KB!$P[,!s3$!3+V'Np+01!/qY%Lp!1$i&Bt!3+V4M!3+V%!'PA1j!11G%!s=2N!tl&!s=%fYf2O6fF!t~%!/&CJN!$Nf$KC!so%!3+Y$KO1O:SKDeQ!s&'!suE!sh,QBtO1O:efB!$:$+N!3+Y$KEQ!&HX2Bs!&I-%KFeQ!s&'!s^%!sT6=S!t+$SKG!&I--!t1$j!$N%$KHQ1!'F{8gp!1%o&!$:v,KI!$5//M!+6b$KIp+01EQKHfeQ!4zK+9Q86Q!0cM/=Z!t15!/Eg'SKJeQ!s&'!sV9!uD&K!$Aa-<Q!2715!u2'!u0-!%~[0M!$H-$K!yw$FQARfe!-l0&=nf9Q5rQ!-ku&!tX%n!t#,!/;W$3SKMeQ!s&'!sL1!tv&N!w:4=xO2SKO!w:7!3'F'!w:4!3&:0M!$Fd$K!z9$DQKOfeQ!4n=+9!$Fa,!tb&{!t15!w:-QeQ!s&'!sV9!uB&R!w:1!uD$>>O2SKS!uD3l!wD6T!u:2>>O2QKTp+01CQKSfeQ!4i~+9!$De,!tb%>@!t#,!wD+UeQ!s&'!sL1!u$&V!t~5RO2SKW!t~3o!t~6X!t~3RO2QKXp+01BQKWfeQ!4eq+9!$Bi,!tX&T!t#,!t~+YeQ!s&'!sL1!t~&Z!t~5eO2SK!3+:5O!&3n0K\!t|3eO2QK\p+01AQK[feQ!4bB+9!$A\,!tV&f!s_&N!&1$&K]eQ!s&/!tb/tO2SK^!tb8!&12-K_!tb3tO2QK_p+01@QK^feQ!4_C+9!$A#,!tb&u!tb,!&-D$K`eQ!s&/!#]T1KO!#]T0a!#]T'8QKaO3SKbeSKcQKb!#]T_!5/&$Kd!#]T2!5/&91!5/&/SKe!s/'f!#]W5!5/,6Kg!#]W/!3es+pB!#]W$h!#]Wz!5-v91!5-v0Ki!#nf;!20-0!+MR%YO!201~!201op!$;^1!#8K+!v5%!s5'!$;l&KjeQ!s&'!s[+KN!sT%K!4Zm&eQ!zCYKdQKfQKgQ!x`q!x->!#Qn2!$:,1!%I3DD1!#O1Cp!$9}B?MQD1O7!#N?\!#Mm3!$8r$yQ!2wQ$!%HS,f3!2B3%!x_+yQA]f4O2SKkO!$9T&Kkf5!8h[&!#MFL!3/5-!4','1!2,;-!09T-oO!2nJ$!$9~~!$9~v!#CW'QBs!|=-4SKleQ!s&/!sU%KKQKGQKNO4efz!$881!|v-!s5'Q7!3-/$KmeQ!s&'!|v,V!|v&V!#4[%K!3/2'y!$7B1!t%%SKn!#e-+KO!3/5'KoeQ!s&'!t+,!3/5%K!3/5+x!$6}1!u#'t!s5,!$6}&KpeQ!s&'!sy,R!sT%KR!$6]'!~w~!~wp!0<U0!4>1'1UO!0<U~!0<U~!y+-qeQ!s&'!sD%KK!wb~!wbt@tQ!3,10!47q'!#<p&L!$Fc~!$Fcw!#7Y%!#3c'!#<w/NO2SKreQ!s&'!#7L%K!#<h%!3,7dNfD!$++0i3J3!18G&JQ5PQB\O1SKsQ?sQB\!#E4_!#Xj%tQ2iQ!#4N%|Q!9@}/000SK!%J/51M!#Dk6!%J/0!93I/!sF$!%J/z1!,{<91!'#d/SKx!%t~h!12'+mQ!%FQ@!$C1/Z!-9:3!$CA$!$C<3!89%$!$C<,z!sK$!0Af03~f!88n0!$CDJ!4~>EH!#iFY4OQ8w!%uWE!:BQ~!:BQN!$VrD!6@X'!$#0+u!#kj+!$E@~!$E@?8iQ1tf6!+G,'QQ1Mf9Q!4k1&:!4k1'KA!#kv+!&N+-!+G4,!%Fw~!%Fw7!$Ep+!#AG'^!#AG%SKy!s8/g!s0+_!s0+!'jUG!#Fo%^O1fnp+!3qI0+01Q!%Fm~!%Fm~!%Fm@!$#d,!1z/$p+01!-nV?K!#G^&!+Xq$!#};7!#}-0!sS$!&LT1!9L^'2SKzQKsO2SK!1fg0BO1!s>$!#75$SK|O1SK}!#~67K|!#~6-~!#~65}!#~64L!9`^+QL0!yG$!s-$!#~6&!9x;1QK{!$$v:!v]P!2'M$Kz!ub'[QKz!zD-!v2&L1O1SL2Q1bQ!s1%3O!2'2EL!2AB&L3QL2!u`'!v:-L!2AB7L!2AB/L!2AB,L!2AB%L!2AB-L!2AB,L!2AB%L!2AB+L!2AB2L!2AB9!&ET$!%C\$3!%ecDK2A!$E`$K!$?]F!3BuD!sL$!3Bni!sr$6!$@'F!3Ba?!t+6!3Ba4L3Hw!3{+$L!#uX'!:mQ%!{],!#u\$A3!#u\-!35w0F!%G5'g02RZ!#t_$!+:CZbQ!36B%!34x$fA!3%r^cfA!3%r%`Q!3%r$>!7:->cQ!3%g8b!#jL-f^Q1RfA!sQ$!2?u$1!+:0-c!+k\7b!sj2\!sj&r!sj%!3%da!7W+$L7!3%d/!1Q3-!#Ek&!:0d&!#H//L8!#H/1fl!#H+5L9!#H+/!:k@/!sF$:!#H+v!9yF&!u<1x!u</SL;!#P-;5|Q!:fQ$!#=/+f}O1fNfq!#O~~!#O~pQ1!-/;%!|$&!#Yn%!|4%2:!#YD$!yRSL7QL8QL9Q!w~q!wR>!2xe/!9z8$!;I`%!s2$g!s,%_!s,%!:_-B}O1fjflfofp!'xt~!'xt~!'xt6!x5~!x5l!#oN'!wK$n!#oH~!#oHpOG!'{A=!;9r&5!:Y|,5!:Y|+!6L]42!:Di,!;#O+O2!,o'>5!0S:$!s$+SL!0_:,L!0_:,L=!2xH4!6MsE!0$2$!33I$!08>%O1!sX%1u!tw5!se%SQ5!2lM/!,kd36L!2wg$!6N?3!6Ew1!t=$!$zo&!+#O@CQ5F!:_0:!:^u'L!0^R%L>!2f94!6NfE!v'/!:\%1!:[n'6]Q!:Z~BZQ:1O3SL?!uv&SL@Q!:ZY>!3J|K!3Jy+!#:<-!3K#+LAO1SLBQ1bQ!s1%!0]s2LA!#Hq&CQLB!#Gz+D!#Gz,D!#Gz%D!#Gz+A!/;I<!wp6EQ5F!6Nj4!{c/e!yj%!-Rc$!wr7f!wrQe!zw7!t30!x&+!#B|$f!#B8&!x3'L@!zc,;!7877O!+$G5FQ5F!,z14!zR&f!uP8!6OlE!uP/!:XZ1!:XG+lQ!:X;0!u7,mQ!:X28Q2Nfjfifh!y|Eg!y|6!,Pu'SLEO1SLF!y|$!s1$G!y|3E!y|'GQLF!y|,H!y|-H!y|&H!y|,!/T~JHQ5F!6OS4!yv/!3Lv+!yv:!6O}E!wL/i!yv7!:US/!se&!:SH&j!yv=w!3-B9Q1!2qEB:Q!3+v4!:Tu'6{Q!:T_0!t@,|Q!:TM6Q2Nfnfmfl!x}Ek!x}6!,yV'SLIO1SLJ!x}$!s1$!/U%2L!3WG&LKQL!3WG'SLL!x}-L!x}&L!x},!0aA<!2o&@!vE$m!wx7!$M=$!2}G/!:Pg'n!wx<78!6Kj3!wv'!sG&:!tQ8!:RG1!:R4'7;Q!:Qv0!t8,<!+u25Q2Nfrfqfp!wnEo!wn6!,ve'SLMO1SLN!wn$!s1$O!wn3!3[J&LOQLN!wn,!2de,L!2de%L!2de+LM!#8k<!uL%B!v=8p!wh7q!wh%!2yA-!:OT'r!wh=F!+sy5!w:$!:PK&7HQ!:P50!sb,I!+s\3Q2Nfvfuft!w8Es!w86!#_,,QO1SLR!w8$!s1$S!w83Q!w8'SQLR!w8,!/V|,L!/V|%L!/V|+LQ!w8=!vd$t!vd%!2w&/!:NX&u!vd=P!+rR3Q!:NA$v!sv%v!sv$!:M='!s<01t!s2&!s@&O!:N<&!sL/SLUO3Q7TQ!:N+-!:NE/!sm%!s9$[!2qB+!2]O-!3sO6z!t'%V!s2+!/Pv$LW!sU&LVQ!:JI'!s@%X!#8^0!/Q86[Q5Ff|Q4sO5SLY!#>1,2!/Q8%!#9N6|!$TF'Np+01@f~f}!y\;!:M{4|!yd6|!yd,!;Wd+f|!sC2O2SL!;Wb,L!;Wb%L!;Vk+L\QLZ!yN9!xZ$!2[3+7U!w:&LW!v6/!uz0L>!ua-!:Mf0!#Y,0O2SL]!s2-!:Mf-L^!/P6A!2mC+!s|/!%$,%SL_O2SL`!v3,~!sF-SLaO1SLbO2SLcO1SLdO1QLcO!&Q:%Le!/O;'!4qW2!/O;9Lc!%}3&!t2'1SLfO1SLgO2SLhQ!2Na'!4t/O5!7Y4&@!u`5p!48]'LiO1SLjO2SLkQ7dO2SLlO3SLm!uD&!2a+%f0!xc$!,2U3!uE$!%7,&1_!uB$SLo!u%N!t0'!v''lO1Q7!/N/BLa!v3]Lkf!/N/8!v3&!tL$SLp!#vf%@!uiA!2u>$!t[^Q7cO2SLq!t_=f0O2!t[COQL`QLaO!/M|,3!4bq&f0Q7jQLifJfBf}Q!/M{$Lj!:Kr3!ur$!:KP'kQ?r!#gp'@=Q@>Q@?!/+=7L?!#3+$r!$Oi,89Q@@O!'`L'!/'l3LqO1SL!'l>'!2?o1!4KD&!2?k-!zt1t!2?sNjQLt!/GdH!v$-!s0,!$Qc%!tM,O<SLu!/Gv&!tf1vQ!:@]4!2v[+MQLt!s;-!-lv'!tE/|!sR0!/H>&LwQ8AQ!-c|UKtQKuQKvQ!$36p!$2\<Q8aQ8ef0QKyQ!:/i'!5A[/!#d{=!:/i&!s'$R!&-ZQ!93B~!93Br!21{%!21o+Lt!s1%!21o?7k!{0&!/PNN!{d$LuO<SLx!21k-LvQ!yl~!ylt|Q!9yc3!4/Y$Ky!|P,^O!9yc5!5Hf$L!$/s/b!zTS!9:w$!zV$O!$tuQ!zV~!zVt!xwS!4TD~!4TD95Q!9vh,\!#~\,flO!9vh~!9vhyLi!#?W%z!2#S-LiQLtO2SL{!2#SELzQL{!-w:bLiQLi!#;2%LiO2!#3s%Lx!2#S0!#3<~!#3<t9JQ9O!#:&'!~a1!#wx<!9fB,!$,T-!9fB&!#:;K!~c~!~c~4Q@r!y}$zQLsO!9`L'Lp!$Nn$L|!za&!#GW+!zh%}!sF$!zhBpQL}!1hjh@O1!s0-!#C&%!s6'!z}1!/##,!z}~!z}wfQ9k!z}:!#:`O!9Nf-^!9Nf+B!{5P!yg%!{5~!{5zL!%\&'LsQ7kO!$VX&!9NfIL=p+01C!#qA2;X!-k`\1E!-k`6!x7%B!#UV$~f2O3SM0O!-kg@M!$Bv&!#i-,!9Mh7!#UR0!-&Y%Q7iQL!9I3+!9L6-!}$$!-k|SL>p!9R26;Y!-kq&M1!vMQ!9QA09of3O3SM2!-f3A!sG$!v42!9Ep7!v41!9Pv&!9Pn'!9J4C!$FY@!#UE$M0!#U/7B!wS1!#U7%!+uE6!-j:A!w:%!,kK%!v~S!zM%H!zM=E!zM$M3f5O3SM4!w?C4!w?XE!zM,M!-KB+!9IcS!v$%!,lz12!z<,!td&!-k%I!9M:0:9f6O3SM5O!-jw@M5!ux5!9I67!ux1!9M'&!9L{'!9HT;!9HO$!u_%!z1<5!z18F!t=1!z1&!+vd6!-id8!v~%!,l<14!v~3!1WxPK!z9=!8e#$M6f8O3SM7O!-iv@M7!z96s!w?DH!z9-!=Uh+!9GyB!v$%!,me15Q;Y!-jSW:F!-jI-:Gf9O3SM8O!-jI@M8!ug6z!ugD!9K0&!9K$'!9G-3Mp!3KU'!#cJA:M!9Fz;!7H;'1!7H;,1!+xa6!vz1U!vz&!%CF17Q;Y!1U|]O!-iC3!y|+L!y|%9f<O3SM!9XB2!-iR2M!9XB5!9F-7!w;1L!y|-!85$+!9E`0!-j+J:S!-iz-:Tf=O3SM;O!-iz@M;!u/6:!u/D!&6S%Q!9H/'!9C}1!9Cx$!w%%!yBB[!9Cq;N!t=+N!yB-N!yB6!1SzPS!-hq3!xd+P!xd%<f@O3SM=O!-i$@M=!v[5!9Bs7!v[1P!xd-<!xd,!9BDO:b!-iP-:!-iP$M>O!-iP@M>!u#6n!u#D!9Dt&!9Dl'!9A>/!1tz$!vw%!xZBk!9A/;R!t;+R!xZ-R!xZ6!v:ED>!-h=-:r!-h=K:t!1Q`L!vA2!1x|,:!-u>+!9?t2!-ho9:v!1Q;L!tF2!9Ah&!9A`'!9>o,!1pX$p+01W!w_C|!9>`;V!t9+V!w_-V!w_7!u&$!-gf9;3!1OSL!uY2X!vy,;!#A|+!9=]0;!#4aD!1ns&!9>p'!9<h'!1k-$p+01[!vFB;;!9<Y;Z!t7+Z!vF-Z!vF=?!u$D[!uo-!}o,;AQ!9;g:]!#4l$?!#}z+]!#}z8]!te'!u9$b!s9&!sC02SM@O3SMA!1M<0M@!$#{$M?O1O2SMB!&uF%M?QM@!1M4;M!5Z:%!u0&;H!u6$!sO%!9:j8_!9:j=^O!92:,^O!61Y`f!u}$2iQK!-o3%!%&f5i!-MIA!9:x+!$a]$!%&`y2!-ZY-!8qx+!#p&<!7P3/!,|z%!$Wq~!$Wqr!#~v/!y<-?i!ye'!8~[aG!y[&!:-`/!1JC,1Rfi!1I|$M!5az3!s_$`O!%Ux-M!5az+f~!s^&EQM!5b80a!$kE$MDp+01\QMEfy!$j}&MCfX!8|q2!$%|$!v%$DlQ!1KF,!tj%rO2SMF!tj3b!tj6G!tj0!s^$HQ!s<-!tj&rO2QMGp+01ZQMHfy!$k}&MFfX!-X^2!$'h%M!%V7$DqQDr!$lOU;MQ;PQ;QQ!9C8p!9B^=;sQ!8v/,!8Tu/fpp+01o!$jV~!$jVq!w5~!w5k!1=i5;!#4y$!s2'p+01!#wM~!#wMq!1=cA;X!1=c4;z!1;[A!#<x'`!#<x'!9??'Q!-L9%!1:|5!#e_4!#eV5;Y!-GS&!-G?@!tN$a!tN+!57t$MJ!tQ$!-G&&!#co/dp+01cp+01b!$:6B`!s{-1!#@0+a!#@08!55r'QMJ!$<D;!tx2!#BR%a!#BR6!17x7;Y!17x4<!17EB;Z!wX'<5Q!16x6!t85P!9>G+!#it,<!16CB!wX+d!u^+!/Y-/<5Q!15s4!w_&hp+0!vC%f!w_Ke!w_1e!w_9e!#Di4e!sC2!wu;!sN2!wu&e!wu6!#b@2;Y!14|4<!14LB;[!vG/H!$X\6!13Z<!%Z00!w:1J!$X=3p+0!%W9$kp+01j!w8Ki!w81i!w89i!w85i!sC2!w8;!sN2!w8&i!w86!-Gc1!9$,&<5Q!1152!sN-?Q!8}z&<5Q!1070!v3%!&OS%p+01n!v3Km!v31m!v39m!v35m!sC2!v3;!sN2!v3&!-Vx7!u]%BQ!8|K,!1-@0!-EDcX!tM%20O1Q<8!-Dz0\!%|}$MK!#Ce2!#MC121!#@P'1O1O2SM!,>T%!#D%&!'@a'!sb,<8O2O1SMNQM!;$z$<QMNO2QMK!-Dq8!-CF%M!%zE3_p!1ik3M!%z;+fz!s^&QQM!%zQ0P!s?&R!s?222!-D?$MPp+01lQM!sT$K!-D?&MQfi!-CG2!#GI,MOfC!-D<,!-CV&!#AZRDfQDgQDhQ!1ssp!1sA=<fQ<i!1sA3!8[UE!sN$g!s0+_!s0&p!1GE&;p!/qF&@p!8[U~!8[U~!8[Uo!xJ~!xJ;qQ<t!xJ4bp!1xe;!$0m,!xT7p!$0q%20!xO%!x<E!8SX~!8SX~!8SX5Y!#C726J!s:&!#C74!-+%3ML!#4_,!#86$!-+%T!-#0%!,~tK!w}$!9121!tU&!s2$SM!'Ne%!-'j7!1Y}A!#<16!s}$!#<1+!1Y\'!#<10!1Yb+Q<:!#;s/MS!#;N2!-&3:\!wS4Y!s:&!v:C<!/G^&!-%ZA!,|o11!,|o3!8PeG5!uk+5!wD-5!xs/!-%Q,!1VVA!w986!w916!w99!%Ns+<>!#@-:!93%2!t{&6O!#GMBDQ<0f_!#GM26Y!s:&!#GM4!-$?0<!']H%Q!8O3R!90c1!t~&9!v{-!8Nk,!1SE@!vy8:!vy1:!vy9!1Rq'!#D?'2:!sC2!w7;!sN2!u7&:O!#GL@74Q<u!,~#6<x!,}B,!1P7A!ug8>!ug1>!ug9>!ug5>!sC2!ug;!sN2!ug&!-5e7!uK%BQ<|!,{a,!1L{%!8Ki$B!<^5$!u@/!8Y47!u41!8Y4+=1O2SMTO3SMU!t|%=4O2SMV!'rH4C!'rH%B!{K0p!#VD$F!s@,SMW!{h+=!8Xb+SMX!#EP$!t#%!sK,p+01L!$,7$!sh+YQMX!'rH'M!$sP+mQ;!sv,ZQMXfe!sK'!6QM+NQ!8Z;+MX!,x^-Q=Kf]!'qyK!<8,$SM[fiQ1PQMUO1O:SM\eQ!s&'!spE!sc+VO!8IA93O!,vcK!yU$!$?I'!1QK$SM]!yX&!$?L%SM^!,vWE=4O3O1SM_!8I<5M_O3SM`eQ!s&'!s@+!&KT5MVO1SMa!,m\6MT!#t\$=0O1SMbO2SMcQ!8Hn1!<;Q/!8Hn9B!'sj%M!=J_$!#t?%!vi&!,l?;M]!sT-YSM!&A&,m!#OA%fQM!wX7!}7$SMgQMe!#N[&gO2QMf!,l?7Mb!8Gv+!<=/a!8XO$SMh!+E62!$6l%!+Bl3!-/`%!#Rr'000SMi!+E35!<=+6Mj!&?o0T!#vE0SMk!#HpnIt!#v$I!<:l$2!<:l~!<:lsSMl!|O,!8G58AO1Q!{j%m!zV%SMneQMne!s]8M!2KW%e!|V$UO1SM!+P~&=0Q!#7V$p!tA;g!}K&q!sj'!}#&b!}H$SMr!,mpAb!#3m7s!|[,fB!,m=41ZQ=1!uN%teQMte!sA0Mr!uD&b!uD&u!&oM%!uD+v!ss21b!u<&w!u:0i!u:&x!,m-J!1`I'!~g+y!~g/=xO2SMzQ!s<-!#:-$!s?%{!s?3a!s?&|!s?22C!&Ts$Myp+02:QM|p!+-U$!&Tv$M{fz!,kS2!#wf&!'g,$MzfT!'tl,!,keF!uV%!6\5'SM~eQM~e!sR8Mx!yg+i!wI%N0!'u'%!wI'N1!t6<!wQ%N2!yg2l!wS%N3!,jtB!wK$!wI,N4!wI/>>O2SN5Q!s<-!wI%!s?%6!s?3a!s?&7!s?22C!&W&$N4p+029QN7!wI%!&W,%N6fz!,iA2!wI&N8!w:$N5fT!'u#,!,iS>!uL%!6[~%SN9eQN9e!sH0N!#;W%1l!w5&:!'u4%!w5+;!sz4!w,&<!w'0o!w'&=!,hlB!w'3>!w'0RO2SN?QN>!w'3!s?$@!s?3a!s?&A!s?22C!&Y/$N>p+028QNA!w'&!&Y2$N@fz!,g92!w''B!w'%?fT!'u0,!,gK>!uL%!w'+CeQNCe!sH0N!8E}&o!w'&D!'u=%!w'+E!sz4!w'&F!w',!,fx72E!&Z00NG!vm0eO2SNHQNG!vm3!s?$I!s?3a!s?&J!s?22!6_I$QNGp+027QNJ!vm&!&Z{$NIfz!,eE2!vm'K!vm%HfT!'ul,!,eW@2!6ah&SNLeQ!s&/!u}&u!u}8!&[K-NM!u}0tO2SNNQNM!u}3!s?$O!s?3a!s?&P!s?22!6`W$QNMp+026QNP!u}&!&\>$NOfz!,c|2!u}'Q!u}%NfT!'vR,!,d6@2!6bv&SNReQ!s&/!}%%MrQ!8<7UMhQMiQMjQ!#An~!#An/?=Q!81f3]!#DX'o!s5&!&2T$NS!s8/!#iMB!sK$!sv'p!',P%!8y?$Np+02Q!#c|~!#c|~!#c|6Q1!&7Y&=!vZ&=!&[H'NTeQNT!&OK,Mr!sI%Mr!&[D'MuQ!#@L$!sJ+!'d,%Mw!'p61McQ!'p6,M^Q!81a4!$m?$NU!#Tq+B!#Tq8!$gz'QMsO2SNVO3SNWO1SNX!'p}1MrQ!,Wo1NV!#NW$NUO1O2SNYQM^!81a9!#N^%!sd%MdQM^QMsO!81aZ!|2~!|2;NQ?Pf0Q!{f1!8#XE]!{s1g!{s,2J!{s+O!{s&!8#X~!8#X~!8#XE2Q=4Q=1O4eQMbQMl!'mU'Mm!s@'SNZeQNZ!&[K&McQ=4QMr!sY$!|&&MoQMp!sa,qQMaQMw!'n8+N!>w-$!'n85N!3E=%O!'Z{0N!8$1&!#S,%l!{;$SN[!}1%N[!'n831!sT/!{A&O!&\~+!{P$;o!~T%\eQN\!~T-N!,I&%N!,I&&N!$o+%eQNDQNEO6QN:QN!7{W/N<!sZ&<!sZ'F!sZ'!u9+!'n%$0!th-o!th1!s5'!&]b&N]eQN]!th/!8$~%N=!'ml'!t`'!sJ,!'}r%NF!'n81Mx!'n8$1!6hX-!#Js+!s8$!s5'!&^9&N^eQN!,gy-Mx!sP%Mx!&^5'N0Q!#Jk$!tP+2!sJ%N2!'n81McQ!7~H1!#[W&tQ1zQMd!xe+!#3q~!#3qi^Q?_!#3q3!#<YG!#3d&!7vh%!#3g+Q!+NH~!+NH~!+NH6!#3G'!xK&mO2SN_eQN_!&`$&McO2e!#33'!s:&q!#</21!'fu%NXO!'fu5!#;5$!sJ$QNYf!7vh=!z%-fQMdQMs!sR1!z1~!z1k!'fw2!#:T=A!'f|~!'f|p!y?0fQMm!#Bx%NO2SN`eQN!7}1%fQMc!#Bp%N!#Bh-!yW/fQMq!#Bp%!&ap&012g!s+$h!&FMG!,5K~!,5K3!sL$!?1m$o!tFH!,14i!s+$r!'afG!7p30`p!3o-&^!%$H<A!$=a7!$c;1!$=a%!$cd'O!#u_%SNaeQNa!'f;~!'f;~!'f;~12~QLg!#n>$!5Xi$!$dz]!5Me$N!/Wd21!/|9+!&fx0!%#Z%!#n;/N!/Wd51J!#n;5N!/Wd0!7pC/!sF$!/D:oK!96JI1[!#RM$O!$e=~!$e=uLbQ?sQLa!xnTNbQNcQNdQ!w6~!w61?wQ!7gg3[!z8%f!#Fq'!;-y$}O2SNg!s8/!#B'A!sK%!sy'!4<z$Jp!%-v&O!$<Y~!$<Y~!$<Y72!&bg'!5cW@!$+H-LfQLcO3SNh!#76-LhQLo!#6q0eQ1_QNh!,&P'!s_&O6Q1g!s>%!#t:$!s>,!tYJL!=l\,L!=l\%L!$VB3!'`{&Lc!'`{'Lc!{B~!{Bk@3Q@6f0QNfQ!zv1b!{$O!zv~!zv~!zvJ!#Oz&!7]9'!%|,$!~X$!#:a%!'X37L!-9K%Ld!,%8:!zA&!&%9:L\!#?6+ieQ!s&-pB!'X97!=S9'LX!&#};6Y!&#}7L]Q!5o0&SNj!&#h,!s3$!'W}'!|<%!7]U$@!|C+L`!'W}4A!'W}%@!$>^0^!$66$!s=3!7]U&!s=%fM!7]U%|!%5yKB!$4g$Nk!sl%1P!wk$:SNleQ!s&'!srE!se,QL`O!7]R/!7\r5L_!'Wm%NmeQ!s&'!sT<=S!sz$SNn!'Wm3^!$1S$No!#o2-@@!#o$+p!#nQ/!;J>$QNpfxQNofY!'WT&!+~S&!%z_/!+wg2!5rm'3SNqeQ!s&'!sS9!u$&r!#|3-!u$&5rO2SNs!u$0F!u$,t!u$25rO2QNtfyQNsfY!$x2&!7]%&M!'O0-!+wm&!&+p$O3SNueQ!s&'!sI1!tn&v!tl4=xO2SNw!tl0L!tl,x!tl2=xO2QNxfwQNwfY!$%8&!+vM&M!+r=/!+uO1!vn/yeQ!s&'!sS9!t~&z!vn6!#~_$!$+F/@R!u$,|!u$2!#~u$|fvQN{fY!#~o&!+t?&!#~\%!tS&!+sK%!vn,}eQ!s&'!sI1!tn&~!tl5RO2SO0!tl0X!tl+O1!tl3RO2QO1fuQO0fY!#|X&!+r1&!#|E%!tI&!+q=%!tl+O2eQ!s&'!sI1!tl%!|L6>eO2SO4!tl0_!tl,5!tl3eO2QO5ftQO4fY!#zW&!+pl&!#zD%!tI&^Q@]O3SO6eQ!s&/!tK/tO2SO!=I1/@e!tK,8!tK3tO2QO8fsQO7fY!#x}&!+ox&!#xj%!tK&dQ@cO3SO9eQ!s&/!#?<~!#?<h!'S<0!#Kh%LO!7[,~!7[,{!#>+,!&;F%!#vf$O:eQ!s&'!#g\+!9%-%N!9%-+!wt~!wtj1!%n|,!'S#2!7[#E2!'5hB!7[I,!7Z`e!<t6%fQ96!'RV'!7Z,T!;Vg/!#zG'fkfL!7Z,~!7Z,y!zU$L_!zk'4SO;eQ!s&/!sO%NrQNnQNvO4!7Xj0l!{I-!s2$!&wy+~!#LR&SO<eQ!s&'!{U,!->o%N!->o&!&7L$!7Xx'A[Q6;O2SO=eQ!s&'!sc+!&8E$uQO3!'QF'l!#r3-!td't!s2&!#r,&O>eQ!s&'!tX,z!sQ%Nz!7YO[!}/~!}/:!'Q:0!zQ$zp+01HO!7YO~!7YOx!wt%SO?eQ!s&'!sA%Nr!wS~!wSn!'Q'3!wV$!w`'f~!'$$~!'$$r!&$f%!|D%!#:`'NO2SO@eQ!s&'!sM%Nr!#:T%!'Pt4!#QVBZ!#QV'OAeQ!s&-!#QV8!'QU<H!+V[2!6NPDL!$a8$!&U1,v!&R#5!6N\+O!6Lq+!&Y:/!#57$SO!6Lo,O!6Lo%O!6Lo+OB!'=q<!6PIGOBO1SODQ1b!s1&EO!&]>0!tn+OEQOD!tf,!3B?,O!3B?%OF!tfEp!'<$5!#lv>!';T~!';T\!':t+p!':m'!y\=!@#\%!+]91!sg/8!sg$1!sf$12S!sf%12m11122f=!7c3$!'Xm$M2r!7_2$MQ2NfXfWfV!xQ=;Q!&c;1U!zJ&!>6A$U!zD,GO1SOH!xu$!s1$I!xu3G!xu'IQOH!xu,!4NR,O!4NR%O!4NR+OG!xu1!t],!&g/$!'x#$!tr0T!tu0A!tu2K!'ES+OK!6F0+2SOLO1SOM!u7$!s1$N!t#/2:!'EG2OL!uF'NQOM!uF'!tE$!'EG$O!2rp$!~&0TQOO!tA$SOP!'EA+OP!}m$!s-$!v7,Q!v7-!?<6%O!?<6+OO!''50QO!7G'2!x#;:!v02RO1SOS!tV$!s1$T!x#3R!u_'TQOS!tn,U!tn-U!tn&!s}+QOR!x#1!tk1!s41!#3z/!zO<YQ1AfUO!#hg+i3N4Hfr!-7T$N!{y%!}V+0!}V9i3O2R!sX%O!}\Ci3P4HfoL!|;$!#:8$i!}%-P!#38>212Vi3Q3Hwb!se$Q!s_%i3R2Bo!se$Ri3S2B!#37$Si3T2Bb!s2$Ti3U2Bh!s2$Ui3V4Hle!-2M$Vi3W4Hopd!s4$Wi3X5Hdist!s5$Xi3Y3Hop!s3$Yi3Z3Hg!+h9$Zi3[3Hg3!s3$[i3\3H1!'Jl$\i3]3H!2'z%]i3^3H1!sM%^i3_3H1!sg%_i3`3H!-9R%`i3a3H!#L:$3ai3b2H!s2%bi3c2HM!s2$ci3d2HK!s2$di3e1F!s1$!#<+$1i3f4regs!s:$fi3g5regs!wg$3go").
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
