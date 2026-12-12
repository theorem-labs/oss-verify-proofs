(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_If6_7 () := KReplay.lz_vm "#$G`C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!s{U4D17b3J6U5If6_16KREGS6C9!soT3J6S:InffastCtx6ffx_ofC!u]e<!u]&State:is_lenbits!t%s;is_dist!t&$!uvY8ISLayout<codeptr_addr!w\_3IS6:is6_LENFIX!sqc;is6_DIST!srY!waGcode!wa{!t&$!waXU!zY/MEMINV!vj\D6U6Segs6u8s6u_seg!zJg6ZIface7arr_lenI!#5H<Z!~GX!w#@9ic_outbuf!#3IeSAVED6C!#57p4f_ob!#6U15Logic2eq00C8!t<UPropExec4getrK!#7{C!#98=1Z!#91-!tj-4True01C!t'@4BvWf!{=V2E1:SymEx2Expr2zw!w9vp!szr6f!~#$!s|r5f_lenC56Stdlib6ZArith6BinInt1Z3add!t@uout!w7uin!w7uhold!s|ubits!w8<2le!sB>t!wp=pow!sC=sub!x5sx_beg!#3]73and00!~R@1!#<1tc_next!xui!t%08ic_input!#Eq;4bool00!#A1Y;!#<N%Safe9window_ok!#:Fts_!t'%K!u=A1!#=$qgetC!t@;9andb_prop!zy=leb!sC=eq!{>s7x_wnex!u&=4and!tCwsiz!~X=3ltbC<!tBT!#?F073FXG4Walk6SIMRESK!#8$rstep!yWh!s}/9copy_tail!t#r;!t#$while3!v{owplac!x:=6leb_l!#I`V!t@147blk_DWP!t8<>pow_pos_nonn!#7S9!#BF$0!sj<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!uy<modulo!#5:r7is_bitsK!#Fk:1!#7i;:comparison!v'>7!sL%e!#6A<list02I!vH5:ZM!s1';!s|%!ug$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!#J@A3!vBN1!wbB!xq=!sF%!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!{bF3Op203K!uOA!y5=!#b>&2!uQF5!t~E!v@G3!uJI!v<F3!sIE4!t;I!uQF7!yr<8B!uQ&!sH6!}g-CZ!sT$Checker_sound!sXA=!sX0!sR6!|W&4f!{B5!#8M&x00I!#X:T6CatSim6msteps!#X}amk!#ToW!#^{27s6u_rom!#?%d6dwp_pc!sod1<!#it$_fram!#@id1;kregs6_kept!#Z~X9!#Z~$Tac6reg_in!#LeA2!#>3;8eqb_spec!#Pgts!#K2$!#73;7reflect!#c=t!tJ$size!#H{rfset_from!#J{q7fromptr!#J}s7copy!#`=t8!v#$len!#SUl6wrap32!vw{2!vws!ux$op!#MqnWB_po!#^{<8lt!}a%!|`<8BoolSpec!#xAe!#N?$W1h!uXn8slot8_in!szn9slot40_inC!#;`68eq_ind_r!#]VY<!#]V%Model3cp!#gt<6to_na!#cJ<6of!sF$!uqm@legB_join_simres!xcd5;w!sz$22a2cC!#?6[<!#?6$_tran!{644Znat5Z2Nat2id!#3Gl9!#3G$_!szX!u}28cpn!#nO$!yLf7cpn_ou!srh!#Zt$op_cp!|So<stubA!y\&I!#7%y0!#7%q6f_from!~U83not!#5Yj2!#5Ys0_in!#MXE7!#Ib75False!#80e55wlegA!#K65;ZifyClasses;rew_iff_rev!t^3Peano2l!#_H>3max!t0B5mkrelI!#Z'?0!#3L8Nat2Z6inj_le!t4Eapp!sK68ZifyInst@!#7G$_!#7n$_eq!#<x<max!#<x6!#NK%or!#X?G6!#:O8!w2%fl!uFB6!uF$2!sLB3inj!uj?7Inj_Z_Z!tY86!#<&$!|Vlm!zqj2C3!$%n$7tactics<f_equal_help!t}le!#@4nw3!#=:k7cpn_len!$<;d5f!$9>b!t`%6cpn!#z:X!#<f6!$#~Y!sq7!$=fY!sq+6!sq$I7srcn!#zUX!td23w3B!z_k3h!#Cvn98".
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

Lemma dpull_cases : forall inp fin hold bits e fin' hold' bits',
  dpull inp fin hold bits e = (fin', hold', bits') ->
  (e <= bits /\ bits' = bits /\ fin' = fin /\ hold' = hold)
  \/ (bits < e <= bits + 8 /\ bits' = bits + 8 /\ fin' = fin + 1)
  \/ (bits + 8 < e /\ bits' = bits + 16 /\ fin' = fin + 2).
Proof.
  intros inp fin hold bits e fin' hold' bits' H. unfold dpull in H.
  destruct (Z.ltb_spec bits e); [destruct (Z.ltb_spec (bits + 8) e)|]; injection H as <- <- <-; lia.
Qed.


(* [comment removed for export] *)
Lemma refill2_cases : forall inp fin hold bits fin' hold' bits',
  refill2 inp fin hold bits = (fin', hold', bits') -> (bits < 15 /\ fin' = fin + 2 /\ bits' = bits + 16) \/ (15 <= bits /\ fin' = fin /\ bits' = bits /\ hold' = hold).
Proof.
  intros inp fin hold bits fin' hold' bits' H. unfold refill2 in H. destruct (Z.ltb_spec bits 15); injection H as <- <- <-; lia.
Qed.
Lemma len_step_cases : forall inp fin hold bits val e fin' hold' bits' len,
  len_step inp fin hold bits val e = (fin', hold', bits', len) -> fin' = fin \/ fin' = fin + 1.
Proof.
  intros inp fin hold bits val e fin' hold' bits' len H. unfold len_step in H.
  destruct (Z.eqb_spec e 0); [|destruct (Z.ltb_spec bits e)]; injection H as <- <- <- <-; lia.
Qed.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : iff_pre s6u_segs is6_LENFIX is6_DISTFIX ROD6_LO ROD6_HI IMG6_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr is6_LENFIX is6_DISTFIX S (is_lencode s)).
Local Notation DC := (codeptr_addr is6_LENFIX is6_DISTFIX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6 sp ZP S I0 P0 WB X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV s6u_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrU.img_hi <= sp := proj1 (ifp_sp C).   (* [comment removed for export] *) Let Hsp1 : sp + 160 < 2 ^ 63 := proj2 (ifp_sp C).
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
(* [comment removed for export] *)
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).   (* [comment removed for export] *)
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).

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
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; mlia]; destruct (Z.ltb_spec b 1); [exfalso| discriminate];
      first [ mlia
            | match goal with H0 : Z.lxor ?o ?k < 1 |- _ =>
                pose proof (Z.lxor_nonneg o k) as HN; assert (HE : o = k) by (apply Z.lxor_eq; mlia); clear H0 HN; mlia end ]
  | |- Z.lxor 1 (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec b 1); [exfalso; first [mlia | rewrite ?Z.lxor_m1_r in *; unfold Z.lnot in *; mlia] | discriminate]
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | rewrite land1_mod2 by lia; mlia | idtac]
  end.
(* [comment removed for export] *)
Local Ltac kr_destr HK := destruct HK as (K2 & K10 & K11 & K12 & K21 & K28 & K30 & K31 & K8 & K18 & K19 & K17 & K20 & K24 & K25 & K26).
(* [comment removed for export] *)
Local Ltac nf :=
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of];
  repeat first [rewrite cpn_in | rewrite cpn_out | rewrite cpn_hold | rewrite cpn_bits | rewrite cpn_len | rewrite cpn_dist];
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob x_window x_input x_wsize x_wnext x_whave ffx_of].
Local Ltac fz := nf; nf; rewrite ?Z2Nat.id by lia.
(* [comment removed for export] *)
Local Ltac chase :=
  repeat match goal with
  | |- getr ?R ?k = _ =>
      first [ assumption
            | match goal with
              | Hf : forall r0, reg_in r0 _ = false -> getr R r0 = getr _ r0 |- _ => rewrite (Hf k eq_refl)
              | Hf : forall r0, getr R r0 = getr _ r0 |- _ => rewrite (Hf k)
              end ]
  end.
Local Ltac fin :=
  first [ assumption
        | match goal with H : getr ?R ?k = zw _ |- getr ?R ?k = zw _ => rewrite H; f_equal; cbn [faddr]; lia end
        | reflexivity | lia | cbn; lia ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition FB (f : ffs) : Prop :=
  0 <= f_hold f < 2 ^ f_bits f /\ 0 <= f_bits f < 64 /\ ic_next_in c <= f_in f <= IN /\ x_beg X <= f_out f <= ON.

(* [comment removed for export] *)
Definition CINV (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) : Prop :=
  KR R /\ MEMI (SAVED6 S P0 WB regs0 X) m' (f_ob f') /\ getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  getr R 16 = zw (I0 + f_in f') /\ getr R 22 = zw (P0 + f_out f') /\ getr R 14 = zw (f_hold f') /\ getr R 15 = zw (f_bits f') /\
  FB f'.

(* [comment removed for export] *)
Definition BINV (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) (md : Z) (mg : option Z) : Prop :=
  getr R 2 = zw sp /\ getr R 10 = zw ZP /\ getr R 11 = zw S /\ getr R 12 = zw (I0 + x_last X) /\ getr R 21 = zw (P0 + x_end X) /\
  getr R 16 = zw (I0 + f_in f') /\ getr R 22 = zw (P0 + f_out f') /\ getr R 14 = zw (f_hold f') /\ getr R 15 = zw (f_bits f') /\
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  FB f' /\
  exists m0, MEMI (SAVED6 S P0 WB regs0 X) m0 (f_ob f') /\ m' = brk_mem m0 ZP S md mg.

Definition SIMRES (regs0 regs : bvmap 5 word) (m : word -> option byte) (pc : word) (res : fstep) : Prop :=
  match res with
  | FCont f' => exists R m', msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom) /\ CINV regs0 R m' f'
  | FBreak f' md mg => exists R m', msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x768)) : word) m' s6u_rom) /\ BINV regs0 R m' f' md mg
  end.

Lemma SIMRES_steps : forall regs0 regs R m m2 (pc pc2 : word) res,
  msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R pc2 m2 s6u_rom) -> SIMRES regs0 R m2 pc2 res -> SIMRES regs0 regs m pc res.
Proof.
  intros regs0 regs R m m2 pc pc2 res Hms Hres. destruct res as [f'|f' md mg]; cbn [SIMRES] in *;
    destruct Hres as (R' & m' & Hms' & H'); exists R', m'; (split; [eapply msteps_trans; [exact Hms | exact Hms'] | exact H']).
Qed.

(* [comment removed for export] *)
Lemma slot48_in : forall regs0, In (48, 8%nat, x_dmask X) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 13 right. left. reflexivity. Qed.
Lemma slot40_in : forall regs0, In (40, 8%nat, WB) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 14 right. left. reflexivity. Qed.
Lemma slot32_in : forall regs0, In (32, 8%nat, P0 + x_beg X) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 15 right. left. reflexivity. Qed.
Lemma slot24_in : forall regs0, In (24, 8%nat, x_whave X) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 16 right. left. reflexivity. Qed.
Lemma slot16_in : forall regs0, In (16, 8%nat, S + 7160) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 17 right. left. reflexivity. Qed.
Lemma slot8_in : forall regs0, In (8, 8%nat, x_wsize X) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 18 right. left. reflexivity. Qed.
Lemma slot0_in : forall regs0, In (0, 8%nat, x_wsize X + x_wnext X) (SAVED6 S P0 WB regs0 X).
Proof. intros regs0. unfold SAVED6. cbn. do 19 right. left. reflexivity. Qed.

(* [comment removed for export] *)
Lemma WB_pos : 0 < WN -> 0 < WB.
Proof. exact HWpos. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma w3_simres : forall regs0 regs1 regs m1 m (pc1 : word) F,
  msteps s6u_segs (mkst regs1 pc1 m1 s6u_rom) (mkst regs (if f_len F <? 3 then ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x664)) : word)) m s6u_rom) ->
  KR regs -> MEMI (SAVED6 S P0 WB regs0 X) m (f_ob F) ->
  getr regs 29 = zw (faddr WB P0 (f_from F)) -> getr regs 1 = zw (P0 + f_out F) -> getr regs 27 = zw (f_len F) ->
  getr regs 16 = zw (I0 + f_in F) -> getr regs 14 = zw (f_hold F) -> getr regs 15 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= f_len F < 2 ^ 17 -> srcn_ok WN (f_out F) (f_from F) (f_len F) ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F -> f_out F + f_len F <= ON ->
  SIMRES regs0 regs1 m1 pc1 (FCont (copy_tail X (copy_while3 X F))).
Proof.
  intros regs0 regs1 regs m1 m pc1 F Hpre HK HM H29 H1 H27 H16 H14 H15 Hg3 Hg4 Hlen Hsrc Bh Bb Bi Bo1 Bo2.
  destruct (w3 C (SAVED6 S P0 WB regs0 X) m F regs HK HM H29 H1 H27 Hlen Bo1 Bo2 Hsrc)
    as (R & m' & Hms & HK' & HM' & A22 & Hfr & E1 & E2 & E3 & E4 & E5).
  cbn [SIMRES]. exists R, m'. split; [eapply msteps_trans; [exact Hpre | exact Hms]|].
  unfold CINV. split; [exact HK'|]. split; [exact HM'|].
  split; [rewrite (Hfr 3%bv eq_refl); exact Hg3|]. split; [rewrite (Hfr 4%bv eq_refl); exact Hg4|].
  split; [rewrite (Hfr 16%bv eq_refl), H16, E1; reflexivity|]. split; [exact A22|].
  split; [rewrite (Hfr 14%bv eq_refl), H14, E2; reflexivity|]. split; [rewrite (Hfr 15%bv eq_refl), H15, E3; reflexivity|].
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

(* [comment removed for export] *)
Lemma legB_join_simres : forall (hd : word) regs0 regs1 regs m1 m (pc1 : word) F wi,
  wlegB_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) hd ->
  msteps s6u_segs (mkst regs1 pc1 m1 s6u_rom) (mkst regs hd m s6u_rom) ->
  KR regs -> MEMI (SAVED6 S P0 WB regs0 X) m (f_ob F) ->
  getr regs 6 = zw (WB + wi) -> getr regs 29 = zw (WB + wi) -> getr regs 22 = zw (P0 + f_out F) -> getr regs 13 = zw (P0 + f_out F) ->
  getr regs 5 = zw (f_op F) -> getr regs 27 = zw (f_len F - f_op F) -> getr regs 23 = zw (f_dist F) ->
  getr regs 16 = zw (I0 + f_in F) -> getr regs 14 = zw (f_hold F) -> getr regs 15 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  1 <= f_op F < f_len F -> f_len F < 2 ^ 17 -> 1 <= f_dist F < 2 ^ 17 -> f_dist F = f_op F + (f_out F - x_beg X) ->
  0 <= wi -> wi + f_op F <= WN -> f_out F + f_len F <= ON ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F ->
  SIMRES regs0 regs1 m1 pc1
    (FCont (copy_tail X (copy_while3 X
       (fset_from (fset_op (cpn X (Z.to_nat (f_op F)) (fset_len (fset_from F (FWin wi)) (f_len F - f_op F))) 0) (FOut (f_out F + f_op F - f_dist F)))))).
Proof.
  intros hd regs0 regs1 regs m1 m pc1 F wi WLEGB Hpre HK HM H6 H29 H22 H13 H5 H27 H23 H16 H14 H15 Hg3 Hg4 Hop Hlen Hdist Hopd Hwi0 Hwi1 HfoL Bh Bb Bi Bo.
  set (f1 := fset_len (fset_from F (FWin wi)) (f_len F - f_op F)).
  destruct (WLEGB (SAVED6 S P0 WB regs0 X) m f1 (Z.to_nat (f_op F)) wi regs HK ltac:(subst f1; exact HM) ltac:(subst f1; reflexivity)
              H6 H29 ltac:(subst f1; nf; exact H22) ltac:(subst f1; nf; exact H13) ltac:(rewrite Z2Nat.id by lia; exact H5)
              ltac:(lia) ltac:(lia) Hwi0 ltac:(lia) ltac:(subst f1; nf; lia) ltac:(subst f1; nf; lia))
    as (R3 & m3 & Hms3 & HK3 & HM3 & B22 & B13 & B1 & B6 & Hfr3).
  rewrite cpn_out in B22, B13, B1. subst f1. cbn [f_out fset_len fset_from] in B22, B13, B1. rewrite Z2Nat.id in B22, B13, B1 by lia.
  destruct (w3J C m3 (f_dist F) (f_out F + f_op F) (f_len F - f_op F) R3 HK3 B13 B1
              ltac:(rewrite (Hfr3 23%bv eq_refl); exact H23) ltac:(rewrite (Hfr3 27%bv eq_refl); exact H27) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(clear - Hopd Bo Hop Hxbeg0; lia))
    as (R4 & Hms4 & HK4 & C29 & C1 & Hfr4).
  eapply (w3_simres regs0 regs1 R4 m1 m3).
  { eapply msteps_trans; [exact Hpre|]. eapply msteps_trans; [exact Hms3|]. nf. exact Hms4. }
  all: fz; chase; fin.
Qed.

(* [comment removed for export] *)
Lemma stubA_simres : forall regs0 regs1 regs m1 m (pc1 : word) F wi,
  msteps s6u_segs (mkst regs1 pc1 m1 s6u_rom) (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x658)) : word) m s6u_rom) ->
  KR regs -> MEMI (SAVED6 S P0 WB regs0 X) m (f_ob F) -> f_from F = FWin wi ->
  getr regs 29 = zw (WB + wi) -> getr regs 22 = zw (P0 + f_out F) -> getr regs 27 = zw (f_len F) ->
  getr regs 16 = zw (I0 + f_in F) -> getr regs 14 = zw (f_hold F) -> getr regs 15 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= f_len F < 2 ^ 17 -> 0 <= wi -> wi + f_len F <= WN -> f_out F + f_len F <= ON ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F ->
  SIMRES regs0 regs1 m1 pc1 (FCont (copy_tail X (copy_while3 X F))).
Proof.
  intros regs0 regs1 regs m1 m pc1 F wi Hpre HK HM HF H29 H22 H27 H16 H14 H15 Hg3 Hg4 Hlen Hwi0 Hwi1 HfoL Bh Bb Bi Bo.
  destruct (w3A m (WB + wi) (P0 + f_out F) (f_len F) regs HK H29 H22 H27 Hlen ltac:(lia)) as (R4 & Hms4 & HK4 & C29 & C1 & Hfr4).
  eapply (w3_simres regs0 regs1 R4 m1 m).
  { eapply msteps_trans; [exact Hpre | exact Hms4]. }
  all: rewrite ?HF; cbn [faddr]; chase; fin.
Qed.

Lemma win_sim : forall regs0 regs m F,
  KR regs -> MEMI (SAVED6 S P0 WB regs0 X) m (f_ob F) ->
  getr regs 5 = zw (f_op F) -> getr regs 23 = zw (f_dist F) -> getr regs 27 = zw (f_len F) -> getr regs 22 = zw (P0 + f_out F) ->
  getr regs 16 = zw (I0 + f_in F) -> getr regs 14 = zw (f_hold F) -> getr regs 15 = zw (f_bits F) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  1 <= f_op F -> f_dist F < 2 ^ 17 -> f_dist F = f_op F + (f_out F - x_beg X) -> 3 <= f_len F < 2 ^ 17 ->
  0 <= f_hold F < 2 ^ f_bits F -> 0 <= f_bits F < 64 -> ic_next_in c <= f_in F <= IN -> x_beg X <= f_out F ->
  window_ok X ON WN F = true ->
  SIMRES regs0 regs m ((waddr! (AddrU.f_inflate_fast + 0x3e8)) : word) (FCont (copy_tail X (copy_while3 X (wplace X F)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_7 ()) [] "#Aq^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LQ!sv&8O1O1O1pB1000S1?g003nS1@g005CS1Ap,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg006Lp,1sp,1cp,1rO3S1Bg007US1Cp,1sO1g0090S1D!s4+:LS1Eg00;YS1Fg00<dS1Gp,1Sg00>0!sM%O4S1HQ1EQ1FQ!sC+?K!sC,If2O<S1Jg00@gS1Kg00B0S1Lp,3mem!u'$g00C<S1Mg00DNS1Ng00Dlp,1cO1O2S1O!uK/P0g00FFS1!s7,!uW$f4Q1BO5f2g00GOS1Qf1O1O:g00HcS1R!vk%I=S1Sf4g00J>S1TQ!wx$JaS1UQ!x0%Vg00K?S1Wg00K[S1XQ15Q1VO2dO3S1YO2g00L>S1Zg00MBS1[f2!w\$3Q!t1$Q1Sf5Q!t#$Q1UQ11!s%$!t$$\O1S1]O1S1^Q1WQ!t$&^!t$$O2Q!sx$NVS1_f3!sx36!sx42!s+$!ye&`O1S1a!s2%b!t&-b!u+&c!t,'OlS1df4!t,37!t,-2Q!tw%eO1S1f!ss-f!ss&g!ss'QAS1h!wV'Q^S1if5O1O2!t&18!t&-!{S$j!sz-j!us,Q!sr$I0g00S3S1kf6!sr59!tv11!uz/lO1S1mO1S1n!t/-n!v|0TGS1of7!uu3:!v|1!sp$pO1S1q!sp-q!sp0U]S1rf8!sp3;!sp1!ti&s!sm-s!vd&tO2Q1Sf<Q1tO2!si/<!si-7O1S1u!sd-u!sd&v!sd%=Q1vO2O3g00W3S1w!s[$3O1Q1[f;O1!zj$WOS1xQ1_f<!~/$WkS1y!v_'!tn&z!t~'8O1S1{O1S1|O2S1}O2!tf$NQ1_f=O1Q1hQ1[f=!so$XHS1~Q1i!s5'eQ1BO1S20O2!ta&Z:S21Q1wQ1sQ1df>O1O2Q1x!s2&Q1}O2O2Q!sI$g00ZUS22Q1of?!sN+!s2$Q1yQ1zQ1r!s?%!sZ,Q22Q1rf@!sU+!s2$!uA$;O1S23!t,0[3S24!#3W$Q1kfA!s\%w!s2&Q1MQ1Ng00\N!#3{'25!sg$1wQ20Q1ifB!sY%Rg00]gS26g00^GQ1BQ1O!se+_TS27!#5O%2S28fCO4g00`nS29O3p,6Hwin_bQ1N!u:+f0O2S2:Q1xf0Q28!uV0g00aN!sS$!s{&f1O3S2;!ug%2;!x6'2!ui$!s$$2O2!#8m$i201ipB1120g00b`S2<g00cCS2=!x6$ifEO1Q1dfE!uN%OO2S2>Q26Q!uQ$c`S2?g00d=!xF&@Q22O2S2Ag00eTS2BQ2=Q1[fE!xm$f2!sM&CO2!sj+gIS2D!sJ&!t8+S2EQ!tQ&~Q2C!sE&O2S2F!s2+!u~$!sL&2F!ts,28O2n010!s#$20000!t<'Q2DQ2@!sg-!tm-!sl$CQ2@O2S2G!sX/1~!sI'!sC%H!t9-B!tt-G!tt-IQ2H!tp+!tI/~!sc&!sF$S2J!u8%2@!sQ$S2K!s4$J!u::!ua%I!ua<1!ua/!v_/!uj,S2L!v_9L!v_?!t21!s401S2Mf1O3!zM$R!tH$>Q29!#4[$26Q2M!s4$O2!sG-!yr'F!x`%F!yr+!s_0!s%%A!wl,FO1Q!yQ,!wa$[!sj0S2N!yL3!s>&O!s2+!uk0O!tM,!yLGF!yL1!t^$!yA6F!yA+P!t--!yA4!ti&QQ2PO!yA<!sr$PO2S2RO2Q!y6&R!y6@Q!uK<!y60N!y63!t^&S!vI9S!vI?!y6?!xB$g00gfS2TfJfIfHQ1TQ1<!#4F,!s%5!#@N-!s%+7O1S2UO1S2VO1S2WO1S2X!#5%$S2YO1S2Z!s4'[!#5@%!s3$\Q1WO3S2]g00i8S2^g00jOS2_Q1Bg00khS2`!s1%mCS2aQ1BfG!#9;$O1O5f0!zv3H!z2%H!zvJI!zv7I!sj%I!w;%b!zv3!s>&c!s2+!wS0c!sa+!zvHI!zv1I!zv:I!zv+d!t--!zv4!ti&eQ2dO!zv<!sr$dO2S2fO!zv+f!zv@e!uK<!zv0b!zv3!t^&g!vI9g!vI?!zvDQ1N!#<u&!xq&f1f!t[$!sC$wf2f1!#<:&S2hQ1w!sF%S2i!sX,!sJ$!sX$S2j!sR%Q2jQ1wf3f!#<x'g00nU!sc%f1n20!tZ'1!tw$000i211mpB0121i221n!s1$2S2k!tr'hpB1121!s+$2S2lf0!zm&K!z%%K!vF%mQ1Of2!u4$Q!s3$O2g00o5p,2fx!#N',p,2ra!#Op-!#PA:p,1CfMQ1[fLO1fNfKfIg010?S2nQ1zQ!#P6&O2S2oQ1xQ22Q1zO2S2p!#B~&!sH+!sE'y!s_3q!w',r!s/'s!se'!ss$tg010gS2ug011CS2v!si/f1O3pB!vd%32Ha!vZ$3S2wQ2tQ2u!so&!t4,!vb$3S2xg011gS2yp,1SQ1U!#F{$2!t?${!s\%p,1S!#D/%2Q!s@%|!#Bv&12XS2}!sb$2z!#BS+!u7'~Q!v@&!#Nn'pO1S30O1S31O1S32O2S33Q!vG+32!vA2!sH%4!v;+35!s/'6!uP&!u~%32!ux,!ur&37!ur0!sk,!ur&38!tl-:O1S39O2S3:!t\-9!t\3!sH$;!t\,<!s/'=!t\19!t\5>!t\1;!t\3?!t\'C!y'+3@!tZ,!s=,!yY1!sT-A!tf,B!s/'C!tf0!sT'!tl5D!tl1A!tl3E!tl%g0138S3F!tC,G!vM-F!tq8!sT/H!tq,I!s/'J!vY1F!tq;K!tq1H!tq3L!v_'|O2S3M!vY-|!t`,}!tO,N!s/'O!vB1|!tI5P!tI0!sk,!tI'Q!tI'rfY!#7/$!tJ+rfZ!w{5rf[O1!|=3!tT1rf\!u{5!tU1y!sO,!sr0!sO$!t^$23O2S3R!t],23!tY2!sH%S!v4,T!s/'U!t^023!v45V!wW1S!v43W!|n,!~Q%XO2S3Y!yG-X!yA3!sH$Z!t\,[!s/'\!y;1X!t\5]!t\1Z!t\3^Q2yp,2ZP!#4r$3_!sP%!s9$O2Q!#5&&Q2}!sL,!wg1S3`f2g014PS3ag014jg015PQ!#7H%!xe$eS3bO1S3cQ3[f5Q!s3%dQ3Tf8!s3&e!y0,b!y07c!x</f;!s\&fQ3Nf>!s3&gQ3IfA!s3&hQ3BfD!s3&iQ3<fG!s3&jQ35fK!s3&kQ2rp-0!#<9%!s%:g0161S3lg016QS3mg017=S3ng017iS3o!sI%8RS3p!s1%9;S3qQ!s%=g019ZS3rO1O1S3sO1S3tO1S3u!s7%vO1S3wO1S3xO1S3yO1S3!wc${Q!t;':9S3|!s1&b!s-%;C!#ZQ$2S3}Q!tX$Q3xO2S3~O3S40!sa%!s?'wO2S41!s4'rO2S42O3S43O3S44O3g01;aS45O2S46g01<MS47Q3mO1!sB$<mS48!s5$g01=MS49Q1NQ!s+$g01=kS4:Q1Nf3O2S4;f:Q!sF-Q!sA%4O2S4<f:g01>IS4=Q1NO1O4S4>!sU88O2S4?f5Q!sP+f:!s2,O4O4f1!s]1!sB%!ss,!s6,!sw$7O2S4@!s_$2!s_A!sU$:O2S4A!tB/S4BO4S4C!t}89O2S4Df6!sU/E!u$3O4S4Fg01>gS4G!s>$g01?ES4Hg01?iS4I!s;'@TS4Jg01A3S4KQ4Kg01ASS4Lg01B3S4MQ!sQ&Q4JQ!sG$Q!sB%WS4!z~&CBS4OQ1NQ11Q1mO1S4PO2S4Qg01CeS4RQ!sD%2WO2S4SO4g01DLS4TO7S4Ug01DlS4VQ4KO1Q4H!t=:ENS4W!sB7Q!tp9Q!tk'F2S4X!tM$2O2S4YQ!t^+!#Ou+4O1S4ZO1S4!#8r$4Q!tk%\g01FUS4]!t07f<O6S4^O7S4_Q!u6A!tr@!t\'2Q2V!|p$4`g01G9S4ag01G`S4b!sL-!{\$cg01HCS4d!s?$SQ4QO3S4eO3!u0+f!t`a`g01HfS4gg01IMS4h!s<$!ve$1zO2S4iQ10Q1{O1O3S4j!tE+k!tEa!t/%U!#3q&4l!ws$c!t,+m!t,a!xj/]O2S4n!t$+o!t$meO2S4p!t$+q!t$m2Q2UO1S4rO2S4s!t0+t!t0dg!t0'7O2S4u!t$+v!t$m1!xC+w!t,+x!t,,W!t,\!y4,y!sVBc!sV$!zk,zO7O8!s$5g01J0!sn,LO2S4{g01JRf0f2Q3aQ26Q29O2!#T:$g01KDf0f2!#T<%dg01L0Q1NQ22f1O3O4S4|i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#Cm$@i2A4__p!t[%A!#@^CQ1wf6!#<A$}!#n$+:O2S4~f;O2S50!#r8$f9Q1hf2Q1~f:!sV$51O2O3S52Q1xf:Q1}O2S53Q!#sb+f4O2S54Q4~!s%&1x!t&'55Q55Q21Q55Q53!#Dr0!s+V127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0!#rt%jO1!#Iv%!s2%1i!s,%_!s@%0!#VJ'!#P5'!#NK'!#Xb%ZPQ1[fjO1fWfYf\f]f^p,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0OEi2B7__arith!yv$Bi2C7__sat84!s7$Ci2D!s7&1!s7$Di2E!s7%79!s7$Ei2F!s7&7!s7$Fi2G!s7&5!s7$Gi2H!s7&3!s7$Hi2I!s7&!s{%Ii2J!s7%6!s{%Ji2K!s7&!s{%Ki2L!s7&!s{%Li2M!s7&6!s7$M!sN'N!s=&8!s7$N!sv'O!t@&0!s7$O!tF'P!s=&2!s7$P!tn'Q!s=&!u|%Q!u>'R!s=&!tA%R!s+$Fi2S!s=&!tA%S!s+$Ei2T!vX&!tA%T!s+$Di2U!s=&!tA%Ui2V!s7&!v<%V!s+$COCg01LOS56Q!$0E$21g01LiS57Q1Lg01MlS58p,2fxfO!#iX%2\!#},&<Q2\O2dO3Q1=efNg01NmS59O5Q!sZ'0g01P8S5:!#c]%MO1O2fNQ59O5O3Q16Q15O1S5;!#~D+!#bI$5<Q1SfPf0O2O3i2W1r!{A$WO2i2X1R!~k$XO2Q!u/-Q!u&$!tI+PQ2]fOQ!t]1Q!tX+N!tX$O!tX'!tP+!tG%Q!tG%!tB'!t=%Q2TfQfPfOQ2]Q2^Q2_Q1BQ2`!s+$aQ1BfN!#k#0!td6RQ2]fQ!td<P!td$Q!td:S!td1!t+5SQ2]fR!t+11!t+,Q!t+$R!t+41Sf2f0O2Q1SfT!t2/Q2TfUfT!s~$!uh9R!uh0!t\1UQ2]fT!t\13!t\,S!t\$T!t\75!t\'W!t\/g01Q!$7O@Q1B!#4x+!#52+HQ1IfWf5Q47Q5;O1S5=!#<6$g01RPQ5=!tX';!#<B'S^S5>f0Q5=O2g01TeS5?O3f2f1O1!#eK&Y1k!y/$YOAQ1!tg]5O<S5@g01UEg01UgS5A!sF&22!tK$W@S5B!#:S$Q!sB/3S5CQ2?!s:02S5DO2Q5DQ26Q5BQ5C!#qx-f1!#p?+ZO1g01WcS5E!#`R'!#r&-Z!#k#$ZO1O2S5F!#n_+!sV'!sK&O2S5G!s2+!#ne-5G!sg+!#p27S5H!t@,!u;+!sp,!tx-!su$!tF'!sQ'O2S5IO!#rP3Z!sI2J!tT-!#rV,5I!u7-KQ5JO!#rV2!ta,~!si&!sL$S5L!uY%!w>,8O2S5M!s:$L!#rm>5K!v0<!#rm-!w40!v63S5N!w49N!w4?!t81S5O!sE0!#rv%!}u1]Q2]f\!}U$S5P!s=+;Q26Q1=f2!#{731!#{43!s/'2XO1S5QO1S5RO1O1S5S!#zi+!#zo%5T!#zo$5U!t/%!y'3[!uP$!#|S51Q!#{_/5V!sn&W!to:!#|h&5SO1S5X!tU3Y!se&Z!v_1S5[!vQ1!v9&O3Q2Tf_f^!vN$!#5{36Q1@f3!s-%!|g%g01Y<S5\f\g01ZUS5]!|c3\!xU%^!s,%_O1S5`Q1dQ!s1%aO2Q5\g01[nS5bQ1Bg01]ES5cQ5_g01^]S5d!sx$aQ5`O2O1O!~t$eg01_nS5f!{4$iQ5eO1Q1_!s-$!sL%Q5_!y<1!u+,!wN/!tl&g!uJ2aGS5hQ5\f\Q!uH&I!sT+!sX%iQ!tg%1[Q5i!}Z0!sF%jO1S5k!u_$!s1$l!{v%!tP3dQ5\Q!uo$Q5cQ5j!s|&5lQ5k!ue'Q5]Q2!s}&m!uR%!sZ/hQ5m!#3%/n!ti'dQ5n!u]$!s-$!v\,oQ!vW,o!vW&o!vW,m!#|T15j!vh;1[!vB0!vv3!t]%pO1S5q!t\$!s1$r!u73p!uk'rQ5q!tt,s!tt-s!tt&!w#+Q5p!#~X>!s41!#=j&i2Z4Hms!#|n$Zi2[4Hwok!s4$[f1!#9T+5H!#3H/!#34-5U!|8-<!#7y%\O1!{Y+O2S5t!#7k,!sD%1d!v0%!#54&^!vB+!#5K/^!sO-!#5K3S5u!$7+05t!$-S-5u!$7+7[f]!tl0!$/-5D!sL'1df]!tt-!~#2!sA$S5v!s2+!u10v!sd-!u14!tC%2Tfaf`f_!#3`:!yh,^Q!#3N4^!yh,wO1S5x!yh$!s1$y!yh3w!yh'yQ5x!yh,z!yh-z!yh&z!yh,w!#:_2!#Fz+!vm-_!vmH`!vm%`!u#%{!vp9!sD&|!s2+!vp0|!sg+!vp=kQ!$+s$[fb!te-!$+j&!s=2O2g01b^S5}g01d0S5~Q1[fc!tx%c!sF&dRS6!#Sw$!sA1!sv$!s2$!s@&O2!ua&!sL/S6!z`$!s>$d!s>%d!s>%2Q26Q!t$+e!sB%e!sB%!t{%!s5$!sC&O2S64!#Cr2!va7g!sR%5!s2+!#@M$6!$7q&65Q1d!s@07!vg7!#tq$!sG%8!~o+!tz%f!tz%f!t8%9!td&66!wI2!ti4i!sW%:!s2-;Q28!}z$1wQ!s3$O2Q2oQ2sQ2wQ2xQ2{Q2~Q33Q36Q37Q38Q3:Q3=Q3>Q3?Q3@Q3CQ3DQ3EQ3GQ3JQ3KQ!#~t+rfu!t4%<!#}T/v!x+%!#wJ0w!sP%=!#xn16>!#}Z2x!$$W56?!#}]8xO1!#}]2S6@Q3MQ3OQ3PQ3QQ3RQ3UQ3VQ3WQ3YQ3\Q3]Q3^Q3_Q3`Q3cQ3[Q3dQ3TQ3eQ3NQ3f!u?+p+01B!uB6p+01C!tH/S6AQ3gQ3IQ3hQ3BQ3iQ3<Q3jQ35Q!#y<F3lQ3mQ3n!#w,0yO2S6B!s:'~!sC1vO2Q42O3S6CO3S6DO3Q45O2Q!#w/'S6EQ!#w,%!#t20;f9!#tC55O2S6Ff9!#tC,6G!sP,@!s@1H!#vS6!s+%<!sP/!t93?!#uL/6I!sR/O4S6J!#vn9!sm+D!sX3K!s73LO4Q!#v0%!#ilX!#qd$!#qQ$s!#iu+4r!{#%MO3S6NQ6MO3!#oD/!#k1_6M!sr$!#m&'6O!suD!#k89\Q!#uD9;O6S6P!tvb!#r0$6M!ujK!#pKl4[O2S6Q!v?+R!#qMl{!#y$'!szD!#p_D!#oz,y!#nR+S6S!s,%TO8O8Q4{Q4|pB212!#c@$!#d[$!#lW$!#lO$!#lG$!#l?$:!#l}$!#lu$!#lm$!#le$!#l]$!#lFHw!#8}$f4f7O2S6Uf7O!#]I%wf8!~\%VQ50!#kt-:O2S6W!#kq&wQ22f9O2S6X!#k~%!s3$YQ!s%$!#kL4S6Z!s51[!s51\!#kyi!#ks'p+01I!#kv%S6]!s8-1[!s0+!#ku3!#<,'!#k~428fNfUfwf|!#kxRC!x>$B!#gI$!#gw$!#h<$!#hY$!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s8-N!sJ-O!s\-P!sn-Q!t$-!#im%!s+$!#ib%!s+$!#iW%!s+$U!s+$!#iA%!s+$[i2\2H!#j%$\!yp$[i2]1H!s1$]f0O!$e+$d!#@1$[!#@1&^!#@1&7!#@136:Q1d!#?t&_!#?t-_!#?tj6<Q6>Q6?Q!#>9d!#=_E!#v@D!#<h:!#:w5!$2>'D!$1w0S6`f3!#;q-a!$2i16F!$36/6b!sF,@!s@1c!#=B6!$5_+6I!tH1!#<p+C!sn1dO4S6e!#<Lg6!$/[,12Q4ZO1S6!ya&g!#<FQ!#;qE_!#<;Z!$-kEsO2S6hQ4RQ6g!#:;'i!#<s:=O6S6j!uK-!#8f&k!#8fy@!#8l$i2^4__p!#q>$^!{'H!#9$$6Uf8!#8w%6V!#~M+;O2S6lf<O2S6m!s=&1sf;O2f>O2Q!#8:2n!#8:i!#}5%!s+$^!#8F%d!#8&'}O2S6oQ!#8I0d!#8Sjy!#}MS!x'$!#8S~!#8S{!s+$!#8M%!#8H+i2_1bn200212_!#R-%11000!s'$f4O1i2`2b!#93$`!s+$_O1!#>k$p,2WBO2S6pg01e6!$[]_Q!%&\3g!%&\$eQ1Q!#UZ$!#Ua-!$}t$P0Q1i!#Up&qfDf>fbg01f@fgO1g01gTS6rfgO1f0g01hiS6s!#vJ%f!${\&!#j6%6tO2!sA$RQ1=f0Q1Z!#V@&1S6uO!$1O$_faQ1SfDQ6tO2S6vf?Q6tO1O6Q!s~5b!s~&w!s~5d!s~'x!s~+_!s~&wO2S6yf?Q6w!s~:f!s~&z!s~5!v0,!#i4%S6{!t0+^!t0&zO2f?Q6z!t,$!#V2mo!wK%|!#V2/p!#V26q!sP%}!#V22~!#V22r!#V2570!#V28!#O-$71!#V5172!#V5jf{!uB7|!#V//73!#?N@Q1N!#Ty&!#?2+:Q1Nf!u3$!#<sDm!#KN/!#9P@S75!#8@&!#Iq%0O2S76!#I^%!vH17S77f0!#6M%CO1fvO!$/I$!#5@~!#5@u!#ENf|Q6~Q70Q!yRe!x~G!y%7!#C0$!y/$2O2S78f1!#C:,79!#C3`c!$ES/!$CG%7:!#@v&7;!y{+7;!#@MHS7<!#?F'f0f!#fd$f1f!#`S0!#>\%S7=f0!#cg-!z1'OO!$6C$!z1~!z1x!#j?$d!$w`%e!zAf!z5/!#6_'!#65$7>!#6_/r!#4C6!#sD$7?!#6_17@!#6_2t!#6_6A!#6_8tO!#ek47B!{|Q!u,+z!u,7{!#6J0CQ3f!|V$!#eY]!#e\4!#eQ+|!s+$}Q41O3Q6CO3!#eC3!}G,F!}$DU!#Kve!$U5D!$T8Do!#`Let!#^ppz!#^p,7D!s1'!#M,|S7E!y,E4}Q50Q52Q53Q6X!s%'YQ6YQ1xf9!$nY0!s+S!#LxaS7F!#^=-C!#^=&7G!s8-1i!s0+_!sL+!$KAJ!#6q&ofqftfu!#LsR!#5\$!#>Y~!#>Y~!#>Y\!#7>-7>Q7@Q7AQ!#5[R!#5/HQ!#>V5!#DOE!#XAU!#X6$!#Z8,z!#Z=-!$ZaY!$`o-7H!sz$!#F-DIQ!%E]'1s!#i=$xf0!#UY$7JO!%E]+!#GU$KQ1xf!#Ux%7L!#FM2Mf0!#U~%CO1fs!#FM~!#FM~!#FM,!zl/!z~&!#FM~!#FMHfH!$um$7N!#d|P!#{f;qQ3zO1S7OO2S7P!#{n9t!#{n%O3O3S7Q!#=N$!sv;7OO1S7RO2S7S!#>D3!sK%u!#|f&7T!#>F5O3S7U!#f{K5!s6'Af;!#I+-VO4!#f{-!#{Z2:Q1Nf6O2S7W!s^1Xf;!#g&+!s@0Y!$ts=4!s62;Q4DO4S7ZO4!sv,!sH3!tX-;O2S7[!t>1\O4S7]!sO,?!sE1^!$tP%7_!#gse7:Q!#g['!#Kq$8O2S7`!#3['a!#?iC!t3@QQ4RQ!#Lc,b!#gtZ\Q6jO7S7c!sgZ!#g}<>O6S7dO7S7e!uba!#76$!#|T'7f!#Dt~!#DtM!$'7EcQ7`O3Q4gQ!$t\%iQ10Q31O1O3S7!#kb'7h!t;Dy!vbd!$o\'4O2S7i!tJ+j!#GUN!#<>\!v/+:O3S7k!tM+l!sdA7kQ4gQ!vI+!$p+8!#H_zi2a5__x1!$m}$!%AB$A!s+$^S7m!#8wJ1wQ1hf1f9O2f!wB$nQ1wf9!#Xj$o!#>T+<O2S7pf=O2S7q!#?/+<O2f?O2S7rQ7p!s%,1xQ1hf8f<O!%?y$S7s!#It$Q22!sj%tQ7t!t++Q1hf<!s>%uO2S7vQ1xQ7u!sa$O!$nXb!#J[la!#Ja$!s+$^S7w!#p^-C!#p^%Q!#Jg0d!#J]GQ1O!#J`,!#KC&p,2P0fffofqfsp,6Hxbeg0!#JnHP1!s+$!#Jz1!#Ax$!#C--U!#A`,!#C-~!#C-]OQ!$jQ=E!$Y$%5T!$lP+5T!$lP+f!$i-2!$ZG'!$Ew27x!$[d>!$Yk37y!t?,7y!t?+!%Xa91!%/a,1Q5RO1S7zO1S7{!su'|!t&/}!t&-}!t&+S7~!$RQ0!uT&!$P=%!$fM\0O<S80!$Pa%!#oy$0!%nW+4PO1S81!%nW+81!%nW$82O2S83!#p,'WBQ!%XF'!#p3$2O!$R&%63!t+01!%o],`O1S84!t+-4!t+&5O2S86!t+8f!t+'S87O!t%=aO1S88!t%-8!t%&9O2S8:!#r61!s{%1S8;!sy5YO2S8<!#tg%f!wk$8=O3!sJ0cO2S8>!sJ$~!$1f2O1S8?O3!u'$!#4~%!v5$4!sh&!s^&d!t&'@O3!sL&!$lO&Q5>f0Q3lQ5;Q85!s/'9!s/&1c!s8'2Q5=O3S8AO3S8BO3S8CO3O2Q5?O3S8D!u$,!#OO$8EQ1SfG!s2%FO3S8G!#6',W!u#%!u'%!$tmCFQ5Ufg!}#?!$M|-!|8&!|V$O3S8!%b+&!{c$O3S8I!$O&0!t$&!wb%!zl:!zd$O3S8JO2S8KQ!y4'69!y:8!z5$O3S8LO2S8M!z%8g!{/1!sj58!sj&NO2S8O!yj2!sd%!sb56tO2S8P!yg&g!~V$!yd06wO2S8Q!yd,gO!$Ri+O1!ya6^!ya'!s[%d!s|'!y^?L!s/'N!s/&6w!s8'J!y^&RO3S8SO3S8TO3S8U!ya+V!t>'!yX$Hf1!$uL%!yR<Q2Tfifhfg!$[aDf!$[a5!|V&O2S8WO1S8XQ1dQ!s1%Y!$[a18W!$[a%8YQ8X!$[a'8Z!$[a+8ZO1Q1_!s-$!$[a%8W!$[a<!{T6HQ5Ufi!{T?h!{T%h!u'%[Q8HQ!{;4i!{;:8K!zL8h!zL2x!t65\!sk-!{99i!#6<+]!zX/!z|4i!#4i&^!sM0!zu'i!#4Z$_!zx+!zn/iO!$Xn+O1S8`!zq5!$@e$!u4$!uP&S8a!{+3!t3&b!{//!z:2J!#4l$c!z=;!x&5IQ5Ufj!%#[2!x&/!u5$!$A{%!x#8j!#<ih1O<S8d!~|2!#4m$eQ!we+x!ta4!sW/2Q!#4o$f!x\8jO!#4o82Q!#4a$g!xc2!sV$S8h!sW6!#4d$i!xm&j!#4d22!#4d%j!xt,j!xK%!tR%1!xq;!yB/!xH'!sk%d!t4'!xk61Sf3!xh%kQ1SfK!s2%l!xt9Q2Tfmflfk!#4'Dj!#4'5!u7'2S8mO1S8nQ1dQ!s1%o!#4'2m!#4'&oQ8n!#4'+p!#4',p!#4'%p!s}'Q8m!#4';!zy1KQ5Ufl!%,x2!zy/k!y>%k!zy<l!zyi4O<S8q!y904!zy&r!zH8lO!#4k5l!t|%!sB$S8s!su05!{?&t!su8m!su'S8u!zi25!{B&v!{B2!sY$S8wO1S8x!sZ4!{E%y!{E&m!#4#$z!{H/5!{H&{!{H,m!y7%!t[%1S8|!{K;!u_$!u{&S8}!{N'!sq%d!t='~!{Q;6!{E$90Q1Sf!$4A$91!{Q;1Q5@!v-3JO2S92Q!vI+x!u+&!tJ'!#3Y06!w@%9!#IS8nO!#3Y86!w=%94!w=2!$z6&!sT3!w7$95!w7&n!#3V26!w4%96!w4,!${0$!sw,!w19!wZ/!su&!sk&d!t4'!w'97!vw%7Q1SfO!s2%8!w'7Q2Tfqfpfo!#3TDn!#3T5!$}>'S99O1S9:Q1dQ!s1%;!#3T199!#3T%9;Q9:!#3T'9<!#3T+9<!#3T$9<!s}'Q99!#@Y<!~O]7O<S9=!x208!yo&>!y>8p!~O7p!z2%!sB$S9?!su09!z5&@!su8q!~O+9A!yb29!z8&B!z82!sY%1S9C!sW4!z;%D!z;&q!}5$9E!z>/9!z>&F!z>,q!x/%!s}+G!zA;!u\$!ux&S9H!zD'!sq%d!t='I!zG;:!z;%JQ1SfR!s2%K!zG9!u{1!wS$LQ!v>+x!t|&!tB'!sW1:!w5&!#DU8r!~D::!w2&N!w22r!~D8:!w/&!#E2$!s|%!~D0:!w+&P!w+,r!v[%r!~DA!wR/!v~'!sk%d!t4'!v{9;!vo%QQ1SfS!s2%R!v{5Q2Tfuftfs!~BEr!~B6r!~B,SO1S9T!~B$!s1$U!~B3S!~B'UQ9T!~B,V!~B-V!~B&V!~B,S!%$X>!u`&!y$&W!xO8s!}U7t!yC%t!u1%X!x:0=!yF&Y!su8u!yF:=!yF&Z!yF2u!|S'[!sW4!yI%\!yI&!%pU$9]!yL/=!yL&^!yL,u!w?%!s}+_!yO;!uY$[!uY'`!yR'!sq%d!t='a!yU;>!yI%bQ1SfV!s2%!#KA5!vp,!tf$!s}%!}51>!vm&d!vm8v!vm:>!vm&e!vm2v!}58>!vj&!#J:$!s|%!}50>!vg&g!vg,v!v>%v!}5A!w5/!va'!sk%d!t4'!v^9?!vR%hQ1SfW!s2%i!v^3Q2Tfyfxfw!}3Ev!}36v!}3,jO1S9k!}3$!s1$l!}33!%<<&9lQ9!%<<'S9m!}3-m!}3&m!}3,j!}3=!xc$w!xc%w!xc4@!xc&n!xc8x!xc:@!xc&o!xc2!sV$S9pO1S9q!sZ4!xi%!#H[$!t&%!xi0@!xi&s!xi,x!v^%x!xiA!sL/S9t!sx,A!sx&u!xv&y!|Y%v!xy;B!xm%wQ1SfZ!s2%x!xy5!tE'y!tE%y!z0-1SfB!tB&!#I-$dfz!z:?C!t3%zQ1Sf[!s2%{!t?1Q2Tf}f|f{!z8Ez!z86!%8x'S9|O1S9}!z8$!s1$~!z83|!z8'~Q9}!z8+:0!z8,:0!z8%:0!z8,|!z8=!vD${!tW%{!vD-6!v:'|!wV$:!v=<F!v1$:2Q1Sf^!s2%3!v=2!%8^$}!{E%}!t3$!%7W'!s<0!t\%!s9$[!s9&!#QV$!sL/S:4O!%8Y&~!s>%~!sQ%!%8V+p+01@!sB$!s0&O2S:5!t-%!sB+[!sB-6Q!%8bDp!%3/&S:7!s5/!%8,$:8!s[&:7!t3&!sC/9!%8k6!#TT0bQ5Up+01D!%PZ$::!s@+J!#TZ$f!#TI7!sY,O3Q2Tp+01Gp+01Fp+01E!%N'=!%@g/\!sm&]!uj6D!z^+:;!%Ix'!s?&!sI3O2S:!#K-,:!#K-%:!#K-+:;!zK9i2b4Hms2!yJ$b!s+$!%;q'p+01A!x=+!&_A%!wv$:8!vi/!vR08H!v91!%<>:!vF$!uU%=!s51>Q28!%A%&!s3$O2f=f4O1!#62/M!#7D$:?!#7D1!t12!&S%$:@O2O1S:!#KS2M!#7S$:!#KS1!s_+O1S:!#KV2M!#7S$:!#KV%!sR'1S:!#KY/M!#5C$:!#KY+!sP&!tg/O1S:!#K_'!t40N!uU&H!uUAGO!#9|8N!uO&I!uO5G!tG'J!sZ4!uO%K!uO,G!#:#2N!uL&L!uL0G!t^1S:M!#:0&!|%&Kp+01Jp+01I!|%6!{y5H!{y9H!{5+!{v/H!sF5O2S:N!{v-N!{v&N!sG,!#72+!uR'P!w9&O!w9AI!w9:Q!w9&P!w95J!w9'Q!sZ4!w9%R!w9,J!yb%S!w</Q!w<&T!w<0J!ta+!t-+UO3!y`4R!tf&V!tf5K!v,&!tc1R!tc&W!tc,K!xv3R!t`&X!t`0K!t`+!&Qp$:Y!xv%!xt&Op+01Np+01M!xtHL!xt9L!xt8L!sF5O2S:!#sO,:!#sO%:Z!xt?T!vM&[!vM5M!vM8U!vM&\!vM,N!x2%!#Lu/U!vP&^!vP0N!u++!zY&S:_O3!x02V!t0&`!t0,O!wW3V!t,&a!t,0O!t,+O!wW%b!u5%!wU$Sp+01Rp+01Q!wUHP!wU9P!wU8P!sF5O2S:c!wU-c!wU&c!wU?X!ur&d!ur,Q!ur3Y!ur&e!ur0R!tP+R!ur%f!s\$6sQ1@Q5hg01iGS:g!%c&$jOS:hQ1[!ud,S!ud9S!sr%i!ug4S!sI3jO1S:kO2S:lO1S:mO1Q:lO3!%on$:nQ1@!wN&Wp+01Vp+01U!wN8f!#E=+!%8r$_f0!vQ1S:oO5i2c1fpB012c!u[$NQ1h!w-$lO1g01joS:pQ!u[$!ts'1S:qO1S:rO2S:!sX$!t_IQ5hQ!vW$!su,T!su%t!v^,T!v^9T!u0'S:u!v^0T!sI1S:v!s,%wO3S:x!vT&y!v$%f0!yO$x!yO3i2d1z!uy$d!uy'_!uv$S:z!uUN!t5'!v_'wO1Q:pQ:tO1S:{!%1h$!tE/!t@0:j!vgX!vX$:u!%yH$!ud$!tR/!v?':{O2!$c/%T!us3!un1!xS'!t[_Q:v!t\?!$\I$!t[?g01kOS:|!#DC%!tK%fZ!sX$!s'$Q2]!tv$Q:ig01lk!%-y_O=g01n9S:}!#IV,!uf'!t=%!#w2/r!#Ip%!s=2Z!t|&!s=%fff?O6f!#5}$f9fN!%+z+rQ6zO2S:~!s6$R!%+o5!v9/!%+o%S;0!sh+!tj%6zO2Q;0p+01MQ:~fm!%,+&1SfZ!t1%;1fEQ6z!&;e%5>Q6zQ8UO2O2S;!s'$3O6f5f1f0!tl/!$;d%^!$4d$;4O2S;5!tz3!x,+!tp-6!tp2;4O2Q;6p+01OQ;5fmQ;4!tp,!t#%7fEQ;4!tp,;4!tp&O2S;8!%0Q-!tg+j!tg&9O2S;:!vc7I0Q1k!vc8;!tq39O2Q;;p+01LQ;:fmQ;9!tq-!t1$<fEQ;9!tq-9!vc+=O2S;>!tt8n!tt&?O2S;@!tt3o!v]6A!tj3?O2Q;Ap+01KQ;@fmQ;?!tj-!t#$BfEQ;?!tj-?!tj+CO2S;D!tj8q!tj&EO2S;F!tj3r!tj6G!tj3EO2Q;Gp+01JQ;FfmQ;E!tj-!t#$HfEQ;E!tj-E!tj+IO2S;J!tj8s!tj&KO2S;L!tj0!tJ$WQ;K!$9>$!th%M!th3!s_$NQ;Mp+01IQ;LfmQ;K!tk-!sG$OfEQ;K!tk-K!tk+PO2S;Q!tk8u!tk&RO2S;S!tk8R!tk/T!tk3!s_$UQ;Tp+01HQ;SfmQ;R!tk-!sG$VfEQ;R!tk-R!tk+WO2S;X!%8Jop+01!%},$;!&br,!s>%_O1O!%e@6!%nq$;!&c$+;!&c$&;!&c$0!sU%a!%$x5;]!%$x7!sU&O2S;^!$U/,!sX$_!%gknj!uQ:k!#:-$!uE'`!%2bW!%2Ceg!$dN,;!$eEDm!$]{CmQ;a!$\n$!%2sG;b!$[F&x!%2s$S;cQ1!%:,+1!#f7+!s8&!z_$dQ1xf2f3O!$Z54!%3J+;ef!$r}%21!#CF&21O1f_p+01eO!td%!${$~!${$~!${$h!}U/!|}&f!}U3a!{&:b!sV%g!wI1S;h!}R6c!}R7i!}R<!&k]/!}O'j!%3OXp+01i!u9:j!}=1k!%3UM!$}Ol!$m083O6!$}=1z!|bHAS;l!tq&21f1Q7JO2Q7L!|-4AS;m!#l[%s!|4,O2S;n!s5,!xU%!%<a~!%<a|!|7q;fQ;hQ;iQ!zES!ykP!s%>!${@2!&qk%Q40!%:7~!%:7L!#9`Ba!$oD&`Q!&h~-;!$t5Dz!tJa!&gq$`!%rGJ!%;c~!%;cY!#<Y;!&cO+S;p!$rH~!$rH$!#3f&q!%<%J1RQ1Nf2Q1hf9Q!&`s$Q1xf3!%1F$;r!#=n-;O2S;s!&`p+!&`f'6W!&`f~!&`fIS;tf!%<]+21!%<]&;u!s8-1i!#?R3!%<]K_!#6p,^p+01`p+01cp+0!#\p$e!%bc~!%bc~!%bcP!#z>$!#7`c;YQ;\Q;]Q!#IDd!#Hj~!#Hj<7:!%oq9!%#'E!&-?$!%#'%;v!#6h'w!#HbJx!uJ&2i!#A{&~!%TW$S;y!#Bs/!#H8'zf0!{Z-!#e+&f}!#>y~!#>y|f=fvp+01!zM$Bp+01Ap+01@OTQ:rg01o@S;{!#cL,!zn~!zny!#F:U!#O`+7H!%C+C;|!{&$6Q7K!yD/S;}!y>/p+01eO!%BR~!%BR{O2O6Q:kg01o^S;~Q:j!xs~!xsv!%0dA!#EB141Q6CO3S<0!#E:;!%@~A8Q4@!%@i4!s2+!sg+<f8!sf06F!s7,?f8!&$</!s?'7W!s?1O4O4!#6zc!'#E-<1!#C3C!&<AR:O6!#EaE!%>K9P!#O~1!#G;[!#[A'!sra!'-#012!%&&$<!#q%$!vb'3!#HGe!tTK2VO2S<4!tJ+5!t$C!%=5f;w!toA;v!%@021:O1O3S<6!%<e1S<!s/$S<!#ICx!%<J&<9!%<JBx!&x`%<:!#_j%22f8O2S<;f9O2Q21f;Q1xf2!'ul&!''#-!#I5'!#?$'9f:O2S<<!#Z#$<<Q3;!#`M5!#IH~!%;8&<=f0Q;nQ!#I30!%^SJ!sT%d!#b'/`p+01b!#HvW!&>0~!&>0{O2O6!#}P%!#{~$p!#{w%!#}P?qQ:lO3S<>!#}K-:sQ:z!#}60eQ1_Q<>O1g0212S<?!sd-O6Q1i!sC'2=S<@!sC1!tcJ:n!$1b,n!$1b%!&hF,!tW'!$3+$:lO2g023IS<A!s6%!#>,~!#>,~!#>,7!s%%!#>317PQ4!#\D4S<B!#>37!&?L64!%UO,<Cf:Q!&?7$S<D!#>/+!#>^%!%X607Wf:Q4BO4S<E!s},?!&?;/<F!#>$e!#oh$!&<m+<G!#9z`!&UW,<4Q4cO3!s'&!&QB'ZO2S<H!#<egcQ4RQ!#;+'!srD!&@YZ6j!tVA6g!'AS/!tXFm!#>Ie!#_j~!#_jQ!ywE!#=x,S<I!#`2+S<J!s/'K!#`D~!#>3+!%STHxf0!#=~$LQ1!&UT&6f1O2!s&$4O2!'sp$7O2Q7qQ21f?Q1xf<!#`d$<M!$Yk%!#`f%5!s5%!%S6%<NQ<N!%S`%!&D<%<OQ<OQ21Q;sQ1xf;!#>VYS<P!#>ei!&D`8!#>n3d!#>x<!$>U'!%Rw'28!#?+5f_f[f}!#>~a!#=X$!#qS~!#qSw!#}j-!$E1-!$Z;+SO1!xy&e!sU2:m!sN%:m!sG'O3O6i2e3A!|3&ei2f2A!$=?$f!#FD$!'zb'1012!s/$0!#z#$]i2g3A1!$/u$g!sS+1!sS;h2A!}F%h!sR=i2i1a!ua$i!s+$!&G>$]!s]$b!s+$[i2j3Hol!s3$j!&Xm+p!$],&[p!$],29!$],<Ip!$],9:=!sz&!$\m$<Q!$\m,!s3$O2g024YS<Rp+01!sn$HfMp!$a$&GQ2]!$Fr%FQ5]Q:@O1S<SO2S<TQ:@Q!$?u3H!$?u%G!$?^0e!$?u%!s=2M!u1&!s=%fYf2O6fE!%+K^MO<S<UeQ<UeS<V!v5%1KQ!+N6/Q!+Mq2!&J63!v&$Q1BO5S<W!to%1Qp!$]o%:e!sxF!s],Q<T!s[%3ag0261S<XQ<S!xE%!s1$Q<SO3e!s5%g027JS<Y!s[$!s?%fA!$Os+M!$|7$<ZQ:AO3S<[eQ<[e!$8R+e!$B1$<\!$8D-:J!$8:'<]!$8:/H!$B~$<!wx$@Q<\f`!$B~,M!ss&^f8Q6zQ;2O2S<_O6!t]&<^Q:C!u/&!s5%!$DM/!u8$S<!'4v$3ef9f4O!$UM&!$an%d!vp'1!sm,!sA'!se&a!sB%!uW-;9O2S<bQ1!$B0=!$a<%!um,c!um2;9O2Q<cf~Q<bf`!$B,,M!t-&df8Q;9Q;=O2S<e!uj,d!t;5!$cr&<f!v'-!sN2!uD&g!v'&!uF0?O2S<h!uF3op!$c$+!u<'i!u<3?O2Q<if}Q<hf`!$BW,M!s|&jf8Q;?Q;CO2S<k!u<,j!t1,!$f\$<l!u2-!sD&!u&&m!u$5EO2S<n!u$3r!u$6o!u$3EO2Q<of|Q<nf`!$Bm,M!s|&pf8Q;EQ;IO2S<q!u$,p!t1,!u$&r!u$-!sD&!u$&s!u$5KO2S<tQ!$AA3J!sA&!&T''S<v!u%3!sG$wQ<vf{Q<tf`!$C-,M!sD&xf8Q;KQ;PO2S<y!u+,x!sl&I!sN&zO3S<{eQ<{!tm1RO2S<|!tm8!sA$}!tm,~!tm3RO2S=0Q<~fzQ<|f`!$C0,M!sD&1f8Q;RQ;WO2S=2!tm+=1!tm,!sN$3O3S=4eQ=4e!$8u}!$\0$=5!$8u2T!$6b9U!sV%6!$8u1=7!$8u5V!$8u5=8!$8u;V!$8u5=9!$8u\\!u9:]!$8u/=:!&7CG7IQ!&3g,d!#p>$U!#p>~!#p>|!#a?,!#8C'!#Cq$!s5'!#az%e!sP,<a!#a`%a!sB,!$JmoQ!tS$!zD2R!x1:!zt&;!zD1!zA6T!+2#I!{Y+S=<!zA1!$J^n]!uE:^!zP/!zGB;xQ!#}w+1d!#}w-pO!&SU~!&SU~Q22Q:@O2S==eQ==e!$@Y%hQ:@!zb028O2e!sA,!zS$!s:$fi!s<&!$|@'!{B1O!s^,<`!{3&OO2efu!{s-o!{s1!s5'!wq0!#?F$!|&2!#Lp%<m!sQ&<s!sJ&f!&#t-r!t,1!s5'Q!+a]$!sv/s!sv&s!sB'fs!sD'!+aw+!st-w!s5,Q!+aj$e!sV3<g!sO%<g!sH'fr!sG$!%#k/!#6?$0Q<`O2eO!xz%!#MD5!#M=+!&m]-1!&m]/NfC!#5t%!&mY%!#g3%!$'C$f~!%5`;:4!$ro1f}!%5i5}O!#gD%S=>!$lK'!%2w/!wo%S=?!#h&+=?!#h&$=?!sG'Q=>!%-'8e!t}K!%7_$=>O1S=@Q1d!s1&A!%7>1!tt+=AQ=@!tl,B!tl-B!tl&B!tlEi2k4Hfr!%ok$ki2l3Age!s3$l!#S:Dm3Alt!s3$m!sS'1!sS<n3A!#]v%n!t$Eo3HK!tb%o!sSC!yf%!tNEp2R!sx%p!sR%i2q1x!s}112q000i2r1e!z%$ri2s3HW!#5]$si2t3Hk!'ti$t!{2-!{+%t!#W6>2!sL'Z!sX%i2u3Hw!ti%uf0O1g028`Q5C!#Mb$26Q5O!'Tn<[!'Tn+5!'WY5!%:9%!s>51w!s2&!'Ya,Q5g!%;%$!sU/!'Rb%6!sp6^!sp-^!sp1!%:u1!'gS&`O1Q!'g<6`!'g<0=CQ!'P:+!'g<3!$W'$=DQ=C!#7P%!su,!'g<1`O1!sL$S=EO2Q!'g'$=E!'Q65O!'Q]&=DQ!'Q]:!|9$S=F!t<&!'Rd/!v4-!tm&GQ!'Rd6=GQ!'Rd=S=H!t>1!%=G6cQ2]fb!%=D$=I!s=+AQ!%=D&5WQ!'dN2!sV&O3Q2Tfefd!sk$!%=8:!%Dj/hQ5\fbQ!'al-!$Zs$=J!s,%K!#6#&[Q=K!'ao4=LO1S=MQ1dQ!s1%NO!'aoE=L!#5/&NQ=M!#5/&Q!'ao+=O!va$!#7z/hQ=O!y\0P!#7j'Q=!%'V$!s-$!#5~+Q!#5~,Q!#5~%Q!sG'Q=!'kM-101Q=L!wd3!%H40!vE+!x|-b!v$,RO1S=S!t\$!s1$T!#7t2R!uk'TQ=S!tt,U!tt-U!tt&U!tt,R!tc1!u&1!#8&&pB112Z!s+$!%@m%!ts/!$j|%!}j$=F!z3/!yw05W!y^-!'ac&b!~1&S=V!~43b!~42WQ1d!+M:%!~4+=JQ=W!}}CbO1!sL$S=X!}},X!}}@J!t:-!}}4S=Y!'bY0=V!'^7-=Y!'bY9c!#4m'!'^d6!'\m'!uj/ZQ!'\`'!#4x4!'\R$=[Q=Z!uyCcO1!sL$S=\!uy,\!uy@[!tI-!uy4!'cI'gfffe!%PPB!~d$d!~d0d!{?,]!~a-]!~a6^O1S=_!{_$!s1$`!~aH^!{t'`Q=_!~a7!$hC$!~a3a!wE0b!~a-b!~a&!}I+O2S=!%77,=!%77%=!%77'Q=a!~a3^!#Ar8f!'e'0e!y?Ef!y?2dQ!&8}'!y?5!'@M$=eQ=d!y?CfO1!sL$S=f!y?,!+o,?=e!tI-!y?;!'ep+h!uR$!'ej,h!uc'5}Q5~!uU&!'sJ0S=gQ!&+?'!#?/$!s8/1!&&:'=gO2Q2D!sD/!#?y$!s|%j!#?L1!&&S$!%T2-!sM$k!tK2hQ!&#L'!t9%kO1Q=h!#@6:!w?-!%|u$=i!t#&m!t#2j!wTCmO1Q=jO2S=k!wT,k!wT8S=l!wW'iQ!%{1+8O2S=m!wZ7!'fX1!to$l!to2nQ!&$@&!#52&l!x?&<!ua3n!sL%~!s2&!sm0o!tX+p!ua<nO1Q=oO2S=q!ua,q!#@t7rf0!#6|/p!#6|/r!#6|7!tx-!'82$=s!t{&o!t{2t!w[+!}36!u'2oO1Q=tO2S=u!u',u!u'6!w9'f0!tb9q!v\-q!#5Z0!t\Mr!s0&[!s0$!si/S=v!tn,v!tn<!%Vl1!th$!%mS$=w!t$&t!t$4x!#y#,!s3$O2!#_mq!#{&$2pQ6A!#_;;D!#_;M!%[>$!#_8{M!x:%!#_83N!tE/!',#{~Q43O3S=y!$qf=!$SL;3!$;f/!$;Q'=z!+bU$!$<f$bf:Q!$;c$!'Th<!s+&Df7!sm/{!s|1|O4f2Q6d!$<TdO!tg$fO2S=}Q4g!'g+M!$<\J!s2&sQ=}O3S=~Q6MO3S>0!sE&6M!s?$!'k>t=~!$>y&>1!$<pM!'Tj$!$8?~!+SuGxf5f8O2S>!#<$$hQ1~Q1hf5f6O2S>3f9O!$Nw%!s6$4!$8N$Q1wf:Q1hf6f7O2!$8Q$6l!s%$!'f50>5!$767!~3'!+S,gp!#kK$!+S0&!s5'!%N%'!$7B6!#7<&!$7K3!$7H+28fcfN!%IB$C!'-w~!'-w~!'-wO!s+$!'Tl%i2v2_!'f6$v!#]\$!#^010!#^07!'UF,!#Bg%lO1Q=n!#@++m!#:f3=s!#=>%O2S>6!'fa,!s3$!#:Io!%t8%!'@g-|!#8Y5!#g0%!#s+>f~!+~&J~!#:i~!%g8%!#:i5I!#:iO!&pmG!'hgM;Q7VO4S>7f3Q7X!'#136F!&~P-f;Q!&~R$!'~Q:!&~|->8!sr+={!s@19!'%c,!'#e$!$g7-!'#Re>0Q!'h/S!#8bD!&~PD!&}n,!#9+~!#9+%!&v|/!&vyO!#92%4f5O2f8O2f9!'xt+9Q>3!#8w$7rQ!#8e}!&u-/f!&u',OO!&u'%!#9''O!#9'0!sG$!sQ,[!s0+!#95ZNfU!$IP$@!#95R!#7[$!#95~!#95~!'f{5!#x?<4O!#pr$!'fp+6pg0299!%^h_!'fc4m!'fc$kQ1Q!&Zh,!#V_%Q8hfJfDfhg02:CfmO1Q6rfmO!%\^/lQ6!'f:7k!$;5-fgQ1SfJ!%lB$>:fEQ!'f72lQ6!'f%7!sm1e!sm&wO2S>;fEQ!'e~2lQ!'ep@!%P'$!sw,d!sw&zO2fE!'eml!'|'X!#3:$!%/UT!%PlCg02;!'/`V!%?B$Y!#I?'<O6S>=!#7>CH!$[bCy!%R%'!#7XH!v9&;c!xE$Nf!+a`%>>g02<;S>?!#=g%1wQ22f2O2S>!&Xm$xQ22f!,>&$f3f4O2S>A!$Y79!#6_'!$2-'@!#5',fOfUp,7Hwnext0O!tr%!#49$!$9'~!$9'>xQ22Q2@!#@v%@Q!&g0+e!{%~!{%A!#Bw7!++-B!#;v+!'ea8!'eW$;O4S>B!'eRf!'@p&4wO3S>C!{E+D!zv+>D!#?0N!#>--f0!'6'$!zB$E!#={$1Q1h!%YI3!#=f1f0!#<-5!zE%IO1fO!%YI~!%YI}!#jH$jO!,\u$!'es{!+L6$>F!#L2/x!#L26y!#L24S>G!#L52z!$GS5>H!#L88z!tJ%I!$GS1>J!$GS\A!#L+9B!u3/S>K!$GSHEQ7Ff0!+'I1i!s0+_!s0'!']UOIO1fufwfzf{!']U~!']U~!']U~!']UB>FQ>GQ>HQ!y=S!xcK!$M8/IO1fyO!'Yy~!'Yy~!'Yyc!#:h~3<Q!'YrU!'Wv,!'T]D!'SrD!'SED!#STO!sH;!'Qo~!'QoM!'P|f!%:5f!'OaH!#k,$7gQ4l!%`%'!'Ol~!'Ol4!s+$!#WeW7nQ7o!#WC%!'Nz-!'Ni$!'N_'!'NK'1~Q34!$t:&O2O!%9z^!#Ho=!#Ah$!s+$!#XP\!+?{<!'NFRI!'NF&lfu!+?z$!'NF~!'NF~!'NF~fK!'CD%5V!'NF,V!'NF+!'-p1!';o-!$-['2@O2S>L!$-U,!'Mb:!,%y$!,~c%!s$,S>M!tL,>M!'MO+>NQ!'MR3!'/l-!'<h/!'%j3G!#X@&!$5,$!&I_0!'M?,!$}i$!-<m'!|7'dO3S>OO2S>PQ1ZQ>L!sj+xQ!ud/!tP,6!tP8!'0M'S>!&P@2!'Lc-lO1S>R!tV,>R!tQ&SO2S>T!#Y%1!'-M$>UO1S>V!s|/!'L\%hQ>U!~R-!&H0+!'LX-lO!$'h&l!x5+W!sT%!#3--!$Xw%!$3p%>LO2!sr1!$1J$1S>XO!&cf,!#pR$!'F4,>O!'Lc&Y!'L~2>SQ8C!'nx$O!'Lc&!t2'EQ1SfMf!ue$YO3S>!#w\+!'>l/O!'LYFLQ5Wfm!{:<>W!$3h,!{'$!zX$O3S>[!'764m!zH;KQ!xX4!z,5O3S>\O2S>]!yt$W!yt/!tU-!s|,M!yt8m!{F:!yq'!yi$O3S>^O2S>_Q!'6>0!'DB%hQ8w!yD9!'DH,m!yD+m!yD&!yA?lO1Q>W!yA,QQ!'5z0!y55\!'L:&t!'LU2>^Q8T!y5'S>`!y8&S>!'EL'EQ!'6T:!y/,Q2Tfofnfm!$DNGl!$DN/!}z%!zB$!$Bc'[Q>!$J20!sF%cO1S>dQ1dQ!s1%eO!$DNE>c!s|&>eQ>d!$DN5>!$@`$!$DN1>f!$8z->g!$DN+>!'Q-$!s-$!$DN'>h!$DN+>hO1Q1_!s-$!$DN%>f!$DN1>c!$DN<!|k6NQ5Wfo!#9#An!#3p'i!$<V%O2Q!|l7o!|l=!{n7!':z7!|j&i!|j/!tE-!|jCo!sz'S>j!s}0_!#741!#~O%k!tL1!|k+>k!|kDo!|k+o!v?+l!|n?nO1Q>i!|n/!#71$o!#ka&!|w'!|3/1SfP!#6H$m!|<=!xG5OQ5Wfp!xG1!'N5,>l!tG'!x89p!x8/!'MJ,8eQ!vv11Sf1Q!#5k$n!x#$l!x#/!t4-!si,f!x#8pO!#5k82Q!#5]$!&}e2!'8=$>pO1S>!&}e/!'MK%hQ>p!x19!'MJ,p!x1+p!#5vEoO1Q>l!x-,!'MN&p!#<9$r!x19kQ1SfQ!x1%s!x1;Q2Tfsfrfq!#5?Gp!#5?/!'LH'S>t!#5?,t!#5?5uO1S>vQ1dQ!s1%w!#5?G!&[n&>wQ>v!#5?6!#aW$!#5?2x!#5?/y!#5?,!'$+$!s-$!#5?+!,8[,>!,8[%>!,8[+>x!#5?2u!#5?;!{p1QQ5Wfr!{p13!#592q!xm&Q!'=S'!{|7r!{|/!'NM,!'NC4!{9$!'=l:4!|?&!'LI'!$H=$!#3H$|!|N/|Q!'<O%!|N/t!t;8!$Gt%O1S>}!t>25!|Q&~!|Q2!w`%?0!#5Y1!'%8$hQ?0!|N9!'NP,s!|N+s!u7'?1!|Q?rO1Q>|!|Q,!'NQ&s!#5Y;!'NE$T!|N$?!'c};Q!'NG192Q!u}7\O2S?3Q1ZQ?1!w--?1!tR'!w--9!#Kc8t!xC:6!w'%?!'NO2!$Ll$?5O1S?6!sZ/!'NK%hQ?5!w-8!'NJ-t!w-+t!#4VEsO1Q?1!w'+!'NN'tO1O1S?7!w-97Q1SfU!w-%!'NH7!#4T$wfvfu!#4TGtQ5]Q=!#mh$?9!#4H+?9!#4H4?:O1S?;Q1dQ!s1%<!#4HF?:!s|&?<Q?;!#4H5?=O!#4H5?=!#4H-?!$|X+Q?>!#4H$?>O!#4H+?!$|Z,?!$|Z%?!$|Z+?=!#4H1?:!#4H;!'O9-!'O/4!yv$!'?r:8!z|&@!#3;+v!}&+A!{3/AQ!'>U%!{3/@!t;8w!t;'S?B!t>29!{6&C!{62!x>&DO1S?E!{60D!{6'D!{69!'OB,w!{6+w!u:+F!{9?vO1Q?A!{9,!'OC&w!#3><JQ1SfX!{6%G!{6;!u3+LQ!ux7!w8$HQ1ZQ?F!w%/FQ!'?W49!#Eg8!'?M::!v~&IQ!'?40!'N|%hQ9!#@M8!'N{-x!ve+x!~uFwO1Q?F!vb,!'O#&x!~u%J!ve9QQ1SfY!ve%!'Rv9Tf{fzfy!~sHx!#@I/!&sG'S?L!#3#,L!#3#5MO1S?N!}[$!s1$O!#3#GM!#3#&OQ?N!#3#6PO!#3#6P!#3#/Q!#3#,Q!#3#%!$wL'O2S?R!#3#,R!#3#%R!sG'Q?P!#3#2M!#Nb<!w;%W!ya8y!ya:<!zg&S!~y,z!|e+T!zv/TQ!'C<%!zv/Y!t;8{!t;:=!zv$!~s2!sS$S?U!sT1!'Pd%hQ?!#]n8!'P`-{!{1+{!u1+V!{4?zO1Q?T!{4,!'Pa&{!{4%W!{49bQ1Sf\!{4%X!{49!ub1!vw$!v@$?V!vh/V!t:'!vh/d!vh8|!vh:>!vh7!sS$S?Z!vh2!#MJ%Q?Z!vh9!'Pa,|!vh+|!~sF{O1Q?V!ve,gQ:!#6N9hQ1Sf]!vY%[!vY5!%8h%@f~f}!~hH|!~h0|!|='S?\!~h-\!~h6]O1S?^!}D$!s1$_!~hH!$xr&?_Q?^!~h7!%/:$!~h3`!~h0a!~h-a!~h&aO!~h-b!~h-b!~h&!$x='Q?`!~h3]!~hB1Sf?!zC&c!~<,}!xG'!zO,!s?%~!|J+dQ!'IV+!z2-A!';i$?e!zh7!$<Y%!zk8A!zk6!sV+S?f!sW6!$Ee$!zu%f!zu9u!zu+!$=}&!u>$!s3'!uA%g!z~?~O1Q?d!z~,!'Rm%!ti'!{2:wQ1Sf`!{2%h!{27!~C%g!sp-!vf1B!vf$!vc;A!vc:B!vc:!sV$S?i!sW6!vc/i!vc9y!vc0A!vc/A!~`E!w2'?g!vc,y!vc,A!vc=zQ1Sfa!vc%j!vc3!~m&Dp!&K&'!~sG!t@$!~v/!vl,!t5$k!~y-k!~y6lO1S?m!}U$!s1$n!~yHl!~y'nQ?m!~y7!#]X$!~y3o!~y0p!~y-!'nP$!s-$!~y,q!~y-q!~y&!'oC%O2Q?o!~y3l!~y=x!xP,B!#W_+p!'SB+!yY-D!~P&r!zk;C!zk:D!zk:!sV$S?s!sW16!'~>%Q?s!zd86!zd1C!zd/C!~I+t!zgBCO1Q?t!zg+1S!$Q0$2!zn,D!zn<!'Ya$d!zn%u!zn5!t5-D!tl/D!|R+!tD,F!tD2E!#?[$v!tG88FQ1Sfe!tG%w!tG1!|5&Hp!'V}'!|5KE!|53E!{m,x!|5-x!|56yO1S?z!zi$!s1${!|5H!#`P&?{Q?z!|57|!|58|!|50}!|5-!%QN$!s-$!|5,~!|5-~!|5&~!|5,|!|53y!|5=!x='F!x=/F!x=6H!x=2G!#kW<cQ1Sfh!x:$@0!x:26!'=P$!t8'H!w@0S@!'=a,Lp!'SZ'!x^>!$>u-O2S@!wk;!w4-!y2%I!y23I!v_'f0O2S@3!wK+!sC&f!'AG'S@4O1S@5!x755\Q@4!x]-@6!uT-!sw&@5!z&2O2S@7!x@,@7!x@%@7!x@+@6!x/1Q@3!x@9pB012dQ!ve%5~!v;1!%6<$!s:2!xo+!uX&Q@!%72$f!$3k&J!sM$!%6z&f!#6C&K!sd1K!'&p$Q!%6iAp!%'?&S@8f4O!%6V@!sS&f4O2S@9O!%0$&@9!%6X8@:!t;&@8!sc,!t1&S@!'aP1!%F}-!#ig&mQ5Wp+01!-E$$S@<!#s/,2!%N5%!#ih5!sY,O!'Q'&!'B#$p+01P!%NAF!zgAO!zg3!'RD$@!-A%$6O2S@>!zj0OO1!s=%!/Db%S@@O1S@A!zm9@!zm/B!zm6A!zm6C!zm-!,,,$!s-$!zm'B!zm3!%\{9!~r$!'ef-f3!u:&L!yu%!yd$@:!wt/!w]0>[!wD1!%;6&@=f6!xi+D!yw6@?!yf,?!%:]6@E!%J[0@D!%8&-@E!%:]Ap!'Uj&S@Ff7O!%8lK!s^&f7O2S@G!tr,G!%8\<!'K'$p!'X:'!#;c>!z$AQ!z$3Q!u8%HO1S@I!$rn$S@J!z'0QO1f8!y/,KO1S@L!z$9K!z$/M!z$6L!z$6!'cg,@N!z$&N!z$,!#[l?!w\8RO1!$u+$!wYOS!,o3%@O!wY,O!%=7Np!%{G&f<O2S@P!%<|,!s3$O2fCf9O!'ll0W!#MW6!su+!%{;%!#Ej3W!#Ej9!-m1$@Q!sW6!#MW,@Q!#Eq7!sM%wO2S@R!#E{/VO1f=!sQ%!t\$!#H#0X!u8@W!u8:X!u8:!sV$S@S!sW1!'^t%hQ@S!u1;X!#@J+!u-'WO1f>!u-,!|U&!te$Zp+01Y!|U]X!|U3X!zn'f?O!'_60XO1f?!{S,TO1S@U!|L9T!|L/V!|L6U!|L6W!|L-W!|L&W!sG'Q@V!#YPDZ!x0@Y!x0:[!x0:!-Lm$@X!sW6!zB/X!x7;[!x75ZO1fA!x7/!s|-\!tU:[!tU%Y!tU4\!tU0Y!tU;\!tU5[O1fB!tU'!yd&_p!''K&]!yd]\!yd3!-E<'fC!yd2\O1fC!xk,ZO1S@[!yd9Z!yd/\!yd6[!yd6]!yd-]!yd&]!yd,\!ydE^!wW:!sl'!wT1_!wT/!sW1!%nT%!we9_!we5^O1fE!we,!t3-`!t3=_!t3?`!t35_O1f!#wH%!xp&cp!&O6&a!xp]`!xp3`!xp+G!xp2`O1fG!ww,^O1S@_!xp9^!xp/`!xp6_!xp6a!xp-a!xp&!#fZ'Q@`!xpEb!w5=a!w5?c!w55bO1fI!sN&6!'oW%!'ky-!vc0c!vc3!%a6'fJO2S@b!vf0cO1!s=%cO1S@dO2S@eO1S@fO1Q@eO!'oF%@g!x-$!xX$gp+01fp+01e!xXJ!'oF$!wa5f0!w`/h!w`5!sa%!wd6i!wd-i!wd&i!wd,h!#PB=!'p\'dQ!u`%!'lO,!uQR!#SE$k!z26!we-fKO1!wf0d!wf3!,pw$@lO1S@mO2fKO2S@n!wl0dO1!s=%!$Eg$!'l2&!v[,p!v[4!$zX,O2O1S@q!vY%r!vY-r!vY&!+La'Q@p!#Su?!vY%@c!vQQ!vAK@nf0!uT8s!uT/!u?'t!u?-t!u?&t!u?,s!u?@5cQ@bQ@cO2Q1@g02<X!%7$p!v9$Q1BO5!v9$f0!u]'@lfef]p+01bQ3aQ<XQ!xb$:fY!&Fe/!,sY$S@u!s9$RQ!'nK8!,-~$@vO!%5P'S@w!sn0f!%67$@wp+01^Q@uf~!%5e&<\fL!'nD2>`!vz%xO!&G[+<\!tG5!zq&yO1S@z!&K]+1SfeQ!/y0%!sX-!xJ%Q@o!zG%{O2S@|O1S@}O3ef6!sc/>^O2Q!sy4>SO2Q!sT$!uS'!#@E$y!#6B-S@!'qp4Q@v!#6e0!vD%Q3aQ1=Q@~O2!t/%6tO2SA0f!ul,A0Q@~!uP3Y!#Ah+|!s~1!tg%NfKQ1N!sY,fQ>\!sY$f0!tK+dfUQ:p!x}&O1SA1Q;{fK!ta$!#ae,d!#ae0A!#c$&NfKQA2O3SA3eSA4QA3!%ccp20!t>%!&Ks2!'X9$!%%34!}Y&A!&Ks2A!&Ks523!%'F5A!&Ks;2!v|%!s~,!sU$9!%P^m2<!uK:=!tH/SA:!%dL_!%dI'44!%d0V6KO4f9Q6J!,QL;9Q6G!,RY-!s=,HO4SA;!&y+ga!%bW&`Q6QO3SA<!%6_&A!%>yC!%b6@QQ4g!'Vm+SA>!suD!,Ie\!'6r'!,:E$!tA'?Q!-NmG!&wL~!&wLX7H!$zC+SA@!$zL{ASA!%e6CRQ1Nf0Q1~f7f4O2O3Q>2Q50!,lt%<;!|v%f8O2SABQABQ<;!#39-!s+J!$yeZASACf!'W7,!,ln&!s5-1[!s0+!%Rd<!%683fjfNp!#br%22!%64R!$yA$!%1t~!%1tui2w7heq_op!/B2$wO2O6QA4QA3g02=`SADg02>KSAEQ3qQ3rO1Q:hf!#ia%!$n#'g02>eSAFQ22fLO2SAGO2g02?BSAHg02?gSAIQ1NQAEQ:pQ1wg02@F!sw+!sk&!#<#&!#<|&!t7&QAGg02@hSAJ!si$I!zd&:h!zd$!{;$q!s}$NQ!tP%0!$m=%qSAKg02AMSALfLfL!t/%fLO2O<SAMO<g02B:SAN!u,+Og02B\SAPQ2!%Kb&!$uy&NQAGfL!#T9'wfL!#F[$!sB'Q22!#Zl$SAQ!tV&MO2SA!sE$!#=op!#=?%S!#=o23!#;J94!#<l1000SAT!#=l55!#=l6U!#=l;5!#=l6V!#=ln>!uH:?!#=l0W!'8Qt!%{='40Q41O3SAX!%{=&!'nL:!-%h'6BO3SAY!,jP$AZ!,jN5!#>mH`!%{b,!-Q23BO!/_J@6b!#?/5!'9~$SA[!#?/Eg02C6SA\!#=Oog!#=O,!-zF$A]!#=R'^!#@JF!sV-_O7!tWXA]Q4R!%Y,,A`Q4^!'7eG!s|CaQ!#B''!srC!#AS[A?!,jp$Aa!#@t~!#@ty4m!%<A~!%<A1!%<;N!#8A$6Y!#A3&f!#{q+wf9Q22O2f:O!#Nz+:Q1~!-g%%AbO3Q1xf6f9O2SAc!so$lf>O2!'Ov%!-/`+!'8i+9!#760!#Ao~!#Ao'!-U_6rp+02E!#Ax%SAd!uU&NQ22O3SAefl!sJ-!#B5$E!#B5RNfOfPp!'K\%24!'r+Yi2x!/Or%!y6%x!#@\,T!#A$,!#A:$!#AL$!#A^$!#Ap$!#B&$!%mq~!%mq8xi2y3z!/TI%yi2z3H!s3&z!%[z%w!#BO$QADQ1x!#VQ%L!#VQ$f!%rZ'AG!s1%AH!zs'x!#A6-1!'nw%g02CZSAgQ<:O1i2{1y!sG${!sM&AfQAGQAJ!#A}+1N!t@$p!ss0!s1,AI!#Bu%:p!#f{$!s>%SAh!#B}+QAMO<SAiQ1}Q1}!#CM&}O2O<QAOQAQQ!#A<j!&}-9!#@p$!#AE25!#>{96!#AE4!#AB57!&=ML27!#A?4!%\J[!#WX$!u,6>!t3/!+/~I!s%+Q!#5T@!s%+!'Rg4!#@s'!+08A!#@W=!s61=!s6':Q1Nf<O2SAjf=!&%'0!sK+<C!sV,!s+%A!'ih-SAk!sv2=O2SAl!sv/SAm!#Aa8!td87[!tZ1!t,,@!s?2!'Tf3!sE-!s\,D!uQ3!#Z_D!#BQQ!'k+8?O6SAnQ!#AZ?!s`9@O6SAoQ><!#AHg!/o1,!-nj%A!/rD'A!/$wa!&A;3<4!#]h%rQ4`O3SAsQA]!&-w$!'Vwi`Q4RQAr!u8+t!#CK\!wE:AO6SAuO7SAv!t&Z!t#:BO6SA!'koAAp!/rL0Ax!vO-!-Jz+!#C<~2ai2|5__x1!#9a$|i2}!s5$!#k;$}!s+$!#C`%i2~4__p!s@%~i304__p4pB0130!#5TVAPQ21f=!#D2'<!#D2%f>!#^R'!#AM$y!#D8$xf=f;O!&Dp07f8O2!-r2&!'UX%f<!-&%$9O2SAz!#E,&Q2!-&V$A{fC!t5%EQ1xf?!'mi&!sH%>O2SA|QA|Q7pQ!'V-$1xf;!'Vo$A}!#Ds[!#E#l!%ZW$|!s+$}!#E9-!s+$~pB1130f!+GU0!0]4$AdQ1wfl!$$$$A!/tH&lO2SB0!#EO0d!#EYO!'W&?fNfOfh!'nz$L!#Eg$+026!#ElR!#`;$!#`}$!#Ea~!#Eao!s+$y!s+$!#ES2!#B{dA5QA7QA8Q!#r8d!#q^B!}i,!&#w2!&#gbwQ4RQ!-8L'!#7$+!#nPE!%gn$k!&$D$B1!%gq&!#6$MSB2!#4>,w!+D+$0f1!~m,Q1~Q>E!&$8@SB3f0!#iy,!{}4p+01J!&$>~!&$>|!s+$!#MF-w!$K82!$&$$B4QAfO2SB5!$La$!sN%B4QAGO2SB!&Mx%!#Mb+w!#Lm/w!#8^&gQ2iO!-<K$!#MX%SB7QB5QB6g02D8SB8Q!#9@5h!#Mc9!s1/h!sS&3a!#Nt$D^!s7%g02EA!&,y$0O2O4!#N0%!tS%2SB9QB4QB4!#M|%B4O2!#O;&iOBQ28Q28!sB&28!#N@uASQATQAUQ!#fgd!#f5H!#=UJ!#el:AYQ=y!#L$+!sM5!'x85O!+7DL7Q4AO4!-Ou3<!#Jm+<!#KQ,B:O4SB;!#ep5<!s6:Aj!sg/O4SB<!#fu=!-Rz'?!tE1=!+97$!sR06!#Ki+!sR0>!#Klv7d!#6AAu!#fZ/!#K{<An!soG!#fZ+B?!#fWi!#K-%w!+J9$B@!#Jmf!+;t%w!#KagbQ1NQB1!#L`'!-MX'!#Ki\Ao!sdE!+:<f!/PfegQ7`!veh!#nc-l!$,/+BA!#>JI!wM'4u!wM2!#io4!&#4~!s+$|!s+$!#i}&B012~!#6SP!#M#$<!#Ll%3f;!#M#&!#M:&3!#M#$BB!#j9,<Q1~!0ou$SBCO3Q>A!#M7/3f4!#M/$f>O!'|7$21QA|fBO2Q!#LW$A|!#J$%>O2SBDQBD!sg0:f;O2SBEf<O2f=!sn%!#Lo~!#LoO!#Li/f0QAdQA~Q!#L=2!&<tE28fN!#L\,!#CK3!#jr'f_p!#jtV!&$N-!#L-~!#L-~!#L-~!#L-~rQ7<Q7=f!$Gk%!$40$0p+020O!'\C~!'\C{!s+$wQ1!'X0,dO!'X0,@{O2e!#I+3!$L$&!#Hy%F!1&^$!sC4GO2SBG!sC%!#I$<B7QBFQBGQ!#Ha^B9!tG-!s0,!#o8%!$N$+!#HA-1OQ1O!sI'OO2SBH!#HD~!#HD~!#HD/!#^vM!s%%!#mR2SQ!/p/+!sB5!#mw2~!$/U$BIO!#H^_?Q7[O4SBJf?!#G2+!s1+:Q1N!#9L$Kf?!#Fs-L!#lA0!#Gu2D!si2?O2SBM!si1N!#m|E!sl'Al!sb/O4SBO!+Cy-!#Hz+!s+%@!/qw-!tY,!sq%j!'-9/BP!td1Q!#IDvAu!#FVD!#IDHw!soG!#ID'O7O7SB!#D[C!#mns=}Q4pO3SBSQ4SO3SBT!#H4'!#DX%\O2SBU!#EWgSQ4RQBS!#EO'V!uCgcQA!u7$W!u&$w!#J8c!#mz9CO6SBXO7SBY!t&Z!uC@!//q$!#sG+BZ!tW;DO6O7SB[!#L+~!#L+&!+^bD!#K8L`!#K8,\!s}C!&LR-!|T@k!xd0!#KO6!#KS~!#KS/}i315__x1!#q]$1i32!s5$5!s5$!#^&$!#Kw0!#r+[!s%%!#L1$?!#Kb%1f>!#L1&@Q>>O2O2SB]Q1xf?f=!#r$1!+_[$B^f=O2f@!#Kr%1wf>QBE!sQ'f4!s@$6!#r2-BO2fF!s7+1s!s7$H!#r/'AO2SB_QB_QA{Q!#LL'7u!#L5e!#LAx}pB1131!s+$2pB!#r><x!#q^-}!#r>$!#Lk5!#r&mQ1Of!#Bw%2EO1!#r70!s=%!#r<X!#GL$!#M4~!#M4~!#M4-!#Gu-dO1QA1O!'}80@{!s:-OR!&Fp+56Q1?Q1?Q!&7k3gQ>Np+01!-lW11!&Nl3!0Rz32YO1SB`O1O1SBaO!&Nw-B!1hW'<QBb!&Nw+Bcf0!&8D4!+EmWi!'%C$0Q1Q!$sy+M!0A>$SBdO1O:!%%^/1!$o%6B!'`o%SBe!%'B-8:Q!s71!&NR02UO1SB!1j=,B!1j=%BgO2SBh!sc2!&Of&!%3H7!-uQ%!$>$%M!v^$!$~Q$!&MBT!s/%Bg!sA'!-sT'gQ8A!&M]'!&Mc6kQ1Sfif1O2SB!-=S0YO2!s$/i332m'pB0133O!&Mp5!y~=h!%F'%h!y~9B!/l2%Bj!y8&SBk!y;ej!y;7NO1f3O3SBl!y;66zO2SBm!y>3!&I_%SBn!xH0OQ!s71!y>-B!/mS%BoO2SBp!sO2!&E0&!y&8g!y&0N!y&C!&M7?!y&&o!sA'!-rx'zQ8R!y&1SBq!y,&SBr!y00j!y0%s!y0?!y&1!%#-%i!x`$!#3e$!%,+G!%%Q&fO1fMO2SBt!%1t75hQBd!%#72Bu!%,B4Bt!%,>4Bv!%#J+BvO1Q1_!s-$!%#J%B!&>3<!{G@j!{G&!-nF%!z}gl!z}7PO1f5O3SBw!z}1!zs5w!zs'x!zs3!s70Bp!s72!z[@i!z[0P!z[1!yN2l!yN%y!yNG!vx>k!vx&k!#3A02Q!#33'!u4&J!w1]m!w17QO1f6O3SBz!#3032!'9r%!w81!&Dz%SB{!vn0gQ!s71!sf$!~w%|!sA2!&L$&!wB8j!wB0Q!wB:1Sf4!w?%}Q1Sfm!s2%~!wKE!}k&m!z9$!w7%!}kPjO1fQO2SC0!}k<z!}k3C1!}k5C0!}k5C!,z;'iQC2!}k%C2!}k+C1!}k=!yh6m!yh&!&a%14!yh3!&HO%!yhXo!yh7SO1f8O3SC3!yh44!yh7C!%/,&C4!yW24!-41$C5Q!sA6!yr$C6!sA7!%L=+!yy8l!yy0S!yy:!&GW$o!yp$C7!yp?!wB5n!wB&n!wB15QBjf1!wB-!&H9%!wBW20!wB%1!wB0TO1f9O3SC8!wB45!wB88!wB'9!}X0vQ!s71!sf$!w8%:!sA2!&M^&!w18m!w10T!w1;7Q1Sfpf1!/0^1!w-0!}p%21!ur$!z;%!}pPnO1fUO2SC;!}p;!vd+UO1f:O!%<|3C<!}~6;!}~6=!}~-=!}~&=!}~,<!}~<!y\1p!y\%20!y\17QBjf3!#8b-!+ja\8O<SC>!zC]3!zC%4!zC0WO1f<O3SC?!zC48!zC8!&I{%SC@!z228!~_&AQ!sA6!zM%B!sA7!~_A!%88$!zT+W!zT;JQ1Sfs!zTC!wF`9O<SCC!wF]!2=h%5!wF0XO1f=O3SCD!wF49!wF8!-SE%SC!&KO0BQ!s71!sf$!w<%F!sA2!&M-&!w581!w50X!w5;QQ1Sft!w5?!~a&5!#Xv'3!~aP22O1fYO2SCG!~aDYO1f>!~a6H!~a6G!~a6I!~a-!'?|$!s-$!~a'H!#=a<!yc];O<SC!#DN\27!yc%8!yc0[O1f@O3SCK!yc4<!yc8!-Mb%SCL!yR2<!~'&MQ!sA6!ym%N!sA7!~'B4!yt0[!yt;bQ1Sfw!ytA!vW[8!vW%9!vW0\O1fAO3SCO!vW4=!vW8O!vW'P!|h0ZQ!s71!sf$!vM%Q!sA2!&KI&!vF85!vF0\!vF;hQ1Sfx!vF=!}:&9!un$!yL%!}:P6O1f]O2SCR!}:D]O1fB!}:6S!}:6R!}:6T!}:-T!}:&!-C#'QC!-z'=!xtX:!xt%;!xt0^O1fCO!#G04@!xq7!s\+_O1fDO!#G>'U!xS0oQ!s71!st$!y#%V!sA2!-qi&!y#88!y#0_!y#;wQ1Sf{!y#?!tW-A!uM@`O1fE!uM,W!u<2A!#3#%XQ!sA6!uW%Y!sA2!&HO&!uW89!uW0`!uW;zQ1Sf|!uW;!{V&=p+02<p+02;!{VQ:O1faO2SCZ!{VDaO1fF!{V6[!{V6Z!{V6\!{V-\!{V&!%m`'QC[!%f8DC!#aR$C]!x0;bO1fGO!%f:+!wj/D!x,$!s`;cO1fH!xj,^!sc4!xO%_Q!sA1!&BN&!xO8<!xO0c!xO::2!%[Y%@!xR=!tX-E!u=@dO1fI!u=,`!u=2E!u=&aQ!sA6!#:gA=!uD0d!#\d:F!uD&A!uD9!zn&Ap+02@p+02?!znQ>O1feO2SCb!znDeO1fJ!zn6c!zn6b!zn6d!zn-d!zn&!+P\'QCc!znEG!wr@fO1fK!zk:H!wo&e!sc;gO1fL!sc<!x9B@!x90g!x9;c!%cz&!x9;!tB-I!u#&f!u#;hO1fM!u#:I!u#CA!u#0h!u#;l!u#&E!u#7!z8&Ep+02Dp+02C!z8QBO1fiO2SCg!z8DiO1fN!z86!%pX5Cg!z86!%pT,C!%pT%C!%pT+Ch!z8EK!wU&j!wU;j!0PP$!wU8L!wUCD!wU0k!#:X:!,1K&H!wU9!t@'!-xi&!t98E!t90l!t9;8!,2^&!t95!xf&Ip+02Hp+02G!xfQFO1fmO2SCk!xfDmO1fR!xf6l!xf6k!xf6!/58,Cm!xf&!/58+Cl!xfEO!x%CG!vn0n!vn;K!vn&L!vn5g02EeSCnQ1N!yh0p!%vM02!&Kd22!&Kd+pO2!v~,IO1fpO2SC!zo$pO3SCqO1!t+$!uL'R!#>6%!&X'+P0!&L:$SCsO!%l,&!&;n$iQCp!-g-%!tb$!wH%tQ!,e4%!tv%Cp!,eU$!t/'Q!#DF3C!&WJ%Q!u_5q!u_2J!u_3J!u_+q!u_/JO1f!%uy$CuO3!uY2S!#E3%vQ!uH-:!uH'u!uH+q!uH'w!uH,qO1Q!sy$!uH'!-y:0Cw!uA<r!uA2K!uA3!-yp&2fr!uA/KO1fr!uA%x!uA4TQBoO2!u>/7!u>'x!u>+r!u>'y!u>,rO1Q!sv$!w`-S!#4w%z!uH0y!uH0!sx%sO1!tW2U!#Id4!$11%2M!&Rk%!sm$!tt&2fsQ;{fs!%rP12!&zE0SC{O!$_A&sQC{O3SC|eQC|!%[\qX!~R$!%A:1!2C'$!%?34!-{p$!%A:B[!%A:M!&9V$C!2D`1!%[Snd!uB:e!uB/!$ZVAAAQ!%gc0k!%gc0kO!$:u&!s0$!%LTMp+01SfNp+02;!w$$!%gf~!%gf~!%gfO!s+$w!&#J,!~,$!|T<L!0P9$!}C6t!}C4V!#57%~!sp8N!}F8tQ;{ft!}F3M!}F1D0!}F+tQD0O3SD1eQD1!}FrY!}F7Z!{&-C}!}7D\!}7N!1ch$D2!}7}e!}7:f!}7_l!}71l!}7+l!}7VT!}7%<p+02[!}7~!}7~!}7fU!#PT4!#:e-t!}78u!}74W!#<8$D3!sp8O!}78uQ;{fu!}73N!}724!}7+uQD4O3SD5eQD5!}7rZ!}77[!{&-D!#;HD]!}7N]!#<B1!}4rf!}4:g!tE/SD6!}7Sm!}71m!}7+m!}7VU!}7%=p+02\!}7~!}7~!}7fV!|H&7!#:Y;u!|H'g02FA!&?Xs2R!#l&$S!#l&/v!#I31!&k+22!#qh%O2fv!#I3-O!1--$SD8O2O3O1QD8fWfKfGQ6!yI$RO1!&?Q/Q!+OQ7!st'PO1fwO2SD9!#3@'_f\Q@Rf6Q6w!&?k,wQBq!vE$2O6!#3X2O!#3X1:!#3X'vQD:O3SD;eQD;!%bQ}]!#3d6^!}Z:_O!#H=F`!#3sM`!#3s6!#3gND6!%azLQ1!$`1?!%<B2!%{N&3{O3SD<Q!1dV6D=!$rqK:Q4?O4SD>f3Q4C!%zt7=zO4SD?!-L}0!+xe/=|!$pW$SD@!-LOc!%8['S!$mm$DA!$fr&DB!$h;C1!$h;`!%Z?$!$mt'DC!$lr]^O7SDD!sgZ6jQ4zO7SDE!$kj~!$kjL!-KN~!-KN1!-7V+!$kC+SDF!$kP~!$kP%!+8,O!$jO$QAbO3SDGQ1x!0OV%DHQ1xf7f:O2SDI!-45-4!%\D$DJO2SDK!+8Z%6lQ!-3m'!%Q:&!%7&%DLO2SDMQ1xQDL!%]M%!#5:-!s+V!%zzk!%\[,!,7g%!#A#&n!#A#0n!#A#'n!#A#UV!t2,!&>;$Rp+02>p+02]p+02_!+iz~!+iz~!+izTwOG!+0==XQBc!2G=2!'~P,2@QD9O!2;0911Q!$h;1DN!$h;+DN!$h;+DO!$i:91!$iC01Q5Q!sw/!t%/P!t%-P!t%-Q!#jl/1!2I:+!+#|+x!u>+!#nk'8<Q1Zp,2WB!#pE0>T!s>9!0It$2!#N~$2@O1SDR!$f3+!+6p'!#B+&QO1fxO2SDS!'Nx'!#Aj$!#?L&!}k$D9!'CS%!sl-DSO!':&/!$bC3!$h>'>SQ8B!$gh5EQ!/x94!tK'!+6=CYQBjfU!x~@S!x~+!x]$O3SDT!s7'P!s7&U!w[-000!sx&!w[6S!w[0P!wC/SDV!w^-_!sA1W!s\-eQDRO3SDX!s7'Q!wU3R!+T7$SDY!wU@S!wU0!sl$DY!wUB!$fi'>^Q8SO3O3SDZ!wX&SD[!w[-{!w[?!#u4%!s'$S!u%$!#u4G!v^$!#t{@x!#J}1!'0%22!'cb'fxO2!sx$!#uQ4D!&w?5DS!#uQ4D!&w?,D!&w?%D!&w?+D!&w?=!zK6[QBjfW!zK?!xP+SO1fzO2SD^O2QDTQ!z@4W!z@;^!z@%!z'%!yn%!y`>TO1f{O2SD_!y`@^!y`6_!y`1!y2/?[O3SD`!y57!v45\QBjfX!v411!}Y1_!u{:X!u{/d!u{-_!}=0i!#5r9o!#5r;2Q8JO2Q!#5j-j!vY3UO1f|O2SDa!vY@_!vY0!sl$Da!vY;kQ:!}$$b!vY5!|`&Xp+02Wp+02V!|`Ia!|`D|!|`2U!|`3!,ct'f|O2!sx$!|`6!$4,5Da!|`6!$4,,D!$4,%D!$4,+Dc!$ZDI^QBjfZ!yL13!|Z9VO1f!%{2$!yZ7Z!$ek4x!se0WO1f~O2SDe!yk0y!yk:~!s>99!yd1{!yd3X!%p?$@O2SDf!yg@e!yg0!so$Df!yg:90Q?jO3SDg!yg7!$d8'!|C%f!uV/95!u>9?4!|C<6!|C4!++3+!u]'Y!u]%AO2SDh!u]@f!u]/!so%Dh!u];7Q1Sfb!$+C$SDi!uc3!|J&!{D$!{8$Z!|JIh!|JC!uB%!|M1Y!|M3Y!{D'!up&!s~$!|P6j!|P6h!|P6k!|P-k!|P&k!|P,!0>o<!+'F%!{E1[!wX%CO2SDl!xp0D!xp:C!{H:L!xi0F!xi3\!t7%DO2SDm!xi@l!xi0!so$Dm!xi;JQ?wO3SDn!xc5!{@+m!uN0O!uN:I!{@<:!{@5P!uU3]!uU%EO2SDo!uU@m!uU0!so$Do!uU;QQ1Sff!{@'p!u[1!{>&`p+02_p+02^!{>Io!{>GE!{>2]!{>3]!{>/EO2!s~$!{>6q!{>6o!{>6!'+X,D!'+X%D!'+X+Dq!#BJ<!{81^!wP%F!xs+!x5'<!'58&!xT9<!';I&!sE;!xs3!sy%!'5S,!tP'_!tP%GO2SDs!xz@s!xz0!0&{/2`!sl%HO2SDt!y6;bQBiO3SDu!y03!t-%t!t-0g!t-0a!t-%IO2SDv!t-;hQBsO3SDw!t-/!z6&!sl$cp+02b!z6Iv!z6GI!z62a!z63a!z6/IO2!s~$!z66x!z66v!z66y!z6-y!z6&!+Hj'QDx!z6=w!vk,b!&-o&2!w80s!w80c!sK%K!x~%!w57wQB~O3SDz!w50!-2y/!ss'!-K6%LO2SD{!-314!s:$1wQD{!u}/!wU0{!vU%!$DL6e!t'%M!|R%!-3D4!sN'f!sN%NO2SD|!t?&!'jQ-Q!'bU0!'TO$!sd+h!sd%!3nL&SD}!#B{0!'aB6qQBj!+cO%SD~!s=+F!#D&$f!#Ck8!+d#+!zw$mp+02lp+02!%,^;!0Fi2!zh7R!zh2j!zh3j!zh/RO!#uC,j!up%RO2SE0!z|7E!%-<5E!%-<5E!%-<,E!%-<%E2!z|+E!%-<9i344Hms4pB113!s+$!-,o4!tz'g!tz%OO2SE3!xA+5M!wd/!wP0DT!w7-!'Yh%!s}+!'YU+!s9-!0GI7I!#7U@I!#7U@I!#7U$1!$`A,1SE4!#7c-I!#7c7l!ue%TO2SE!'m#1!'Y?3>:!tN<J!tmAJ!tm%!t_->;!tX3m!tX%UO2SE6!tX6!{4%31p+030p+02!%&z6!{+DV!{+2n!{+3n!{+/V!{+/n!to%VO2SE7!{+88!{+67!{+69!{+-9!{+&9!sG,!#6q+!v^'L!y3AM!wD><Z!w=/:!#F#230!uL%XO2SE:!w=8!t7-N!xUAN!xU4!0KB+!t>'!/M?%YO2SE;!t>4!xS&5p+034p+033!xSWZ!xS132!xS232!xS/Z!xS-32!tm%ZO2SE<!xS8=!xS6<!xS6>!xS->!xS&>!xS?P!v{AQ!v{5T!v{34!u4%\O2!vx6!sr-R!-qn$E?!su0X!su35!su%]!su4!wm&9p+038p+037!wmW^!wm26!wm36!wm/^!wm/6!th%^O2SE@!wm8A!wm6@!wm6!-Q5,E!-Q5%EB!wm?T!wN5^!vW38!tm%`!vW5!'Uw?!v?3a!v?29!v?39!v?/a!v?/9!tP%aO2SECO2O3SED!vB2!v?6C!s:-SEEO1SEFO2SEGO1SEHO1QEG!w1&SEIQ1!'Vs%3=p+03<p+03;Q2]Q:o!'T|2h!v}$G!$V7&!#:C/JO1SEKO2SELQ!'Qo&!sx3!yp6!vH'EJ!v]<b!v]2:!v]3:!v]/b!v]/:!v]%bO2SEMO2SENO3SEO!y|4!+PK/E!+PK&E!'s\-SE!0LA$ESO3SET!v\&!-GN%f0!z/$!0DNA_!vZ$SEV!v?N!t0'!wC'SO1QEK!0G6AEE!wI]EQ!'Uv/!tJ/OO1SEW!tM$!uC$!s6$X!tV>!v\'!t\_QER!t]6EWf0O2Q!tL:!y`+ED!|69EEO!'W:%GK!$>`s3=!$>`$~f0fWfOfrQ!'W&$!tX+f:f6!|a1N!|a'!{V&O1SEYO2SEZ!$-,&=Q!'uV$N!$`\/!$>Z/C!$U+$E[!s9$R!'Wu4!$A\%3;!t</c!t<%\O2SE]O2SE^O!$>z'SE_!'Ub-!sm2!|k,O2SE`O1SEaQE_g02HSSE!05X$!s`%ZQE`!sf8QE!$tl$!$?i%=!#Pl%!#=N$c!$@$1!sW$!}G/!+Jb&N!tU$QEdO3SEeeSEfQEeQA!1Z+$N!uv8!up%!u/$gQE^!#8R%NQEg!vM9AFQ22!s[&SEhO2SEiO2SEjO3!&67,R!$54$!&5O-!s9+Q!&XC$1!%vj%0O3!&XL0QEgQEg!ui&EgO2QE^QEj!&6ra!zW'P0!t$%!s1$O2QE]QEi!&7vg!v=$!s0,!&7v,3;!|z%\QEh!'%NOh!zY,!sa&1!'E3>AKQALp!'p,&!yL&!xO'<O<OBSEkOBO<QAN!x4/lQ!'D{,!s<&!xu'!tN&!'3n'!t$%22!sH-Q!'E+'Em!y6,dO2SEnQ!'E/r3H!{Y%o!$G=13!+;}%!$G=23!$o^$!$9%/SEp!$G@43K!'E/5Eq!$GC:3K!s~2!sU$r!$T;m3!/'793U!tH/SEs!-,Xh!'E5744!&]j<!'EC5AZ!&<C3!&<EM!&]f,!3+$/!&^7+@!&\4/Et!-A8$F!&;WA<Q4AO4SEuf<QB<!&]<7B=!&]#~!&]#@!&0B+!'DXX!&me$!&:^'Q!&\|e4w!$KG+6gQ4n!,Vs'!s}an!/Zm/!$J3Y!&5?C!3~D-!'__-QAn!&ZWe!t+-!/pQ0Ev!$Kke!tLE=}!t?+w!suC!&\?-!sH:!&8O,!&=yG>CO3SEx!0>-,c!,ub,u!~Q$!&8Q:!&\x~!&\x3!&\o\2!#;4+f2!#;1$!&\j/3Q1~f;f8O2O3Q1xf9f<!sV%A|f@O2Q!/Y:1<O2SEyQEy!#Bd'f9!&8+%h!3v$$:f<O2O!%-P-!s+S!&\Js!$f;,3[!'HH&Ez!#>a'2CO2SE{!sH-!#Ep$!s0$!'HFO!ss$!#A^%[!,^C&!&\f$2kp+03J!/Yh^!&6V~!&6V~B212wO8SE|QE[f\!/D^$W!#LF%}fFQ8N!$cL+8NQDZ!#B_$~!$gK,E}!#Kt-EZO2O1SF0O3eQEW!%-_'!#N#%QENO3SF1!$h1-WQ89O!$rB0i!#Pa,O!#Pa9R!t7%2!s,%3!'zM'Q!#O'3BoO2SF4!#O-<!sG%5Q!#N='EaQE_QE|QF5f[O6QD3fFQBo!v&,Bo!v&&!v#-D3Q!um+!uX3BgO2Q!ts$f2Q!#MF$!#F-pFO1O2SF6!#F-2G!#Cd9!#F^$F7!#F11F8!#F15I!#F15F9!#F1;I!#F15F:!#F1M1!09QV!-7RPm!#8wDQ1NQAyQ!-6n&SF;Q7KQ;d!#5j4!#th,p+02f!-6:,!&d1-!&cS~!&cSC!'mo&2@O2e!z@lF6QF8QF9Q!xNP!#KYC!/HL93S!yp/!&heI2!#sd+f]O!&ha~!&ha~!&ha&!4vP$!#5@1wQ20!'rH'dSF<Q!#Z0+wQ20QE]O2!s1'i!&hIB20Q2!#Wd%Q2!#Wb+EkO<QElQEmQ!#SvjEoQEpQEqQ!#R/d!#QU|!'0L-3~O!'0L:!&f|'D<Q43O!&fw_<Q4?O4!#Q_+Wf<QB:!&fU9!'/k8!sv3DO4SF=!&eo8!#Rv1!s+&A!-m+/F>!'120!&e_u^!#P;F!&e_F`Q7d!'/PpSQ4nO3SF?!#QUl!$uN+F@!#:WC;!#QzYA?QAnO7SF!#N_C!#Pdf!#P7E!&a>N>!'Sj,SFB!#OF~!#OFlQ<O!#N}%2!',8'Q1wf;Q22!+f|$!#OF'<!$t'$7O2SFC!#OI$8f;O2SFDQ1w!-O$%FE!#OX%A!#OX-!#ON%!-q8%;f<O2SFFO!$t_~!$t_D!#OE8EzQAe!#N;%!#O'c!#N~+Q2!#N|0H!#O%W!#=2$!&^Y~!&^Y~!&^Y12!#N;$!#KE,!s:$F2!#>n51h!+Rh/SF!'#z$!#?#$!#>|/1hQE]!sQ0H!'$j-Ei!sB0I!'$iEFHQFI!#oqb!#?z&!yE,!yN,aQ!#{Q,O2!'$f'BH!#@P~!#@P~!#@P+!'$[e!2uS+!s%$7RO1SFJO1SFKO1SFLO2SFM!%4n3!s[$FKO2O3!sn0FJO2SFN!'%C+!'%+$!#A^;!t%+FNQ!'%WTBJ!#kl+?f7Q!'${B!s6&?Q!'$a9BO!'#i+D!'#T/FO!#l08!'#kIBR!#?dowO3SFP!#?dgw!-C/+ApQA]!#k:iw!#@c1Q!sud!#ix&<2O2SFR!t$+S!t$a!'%H36Q!v~&T!'%H$FU!'%H'!tD+!tAaS!sr$T!u8+!'%=`!'%/%!4dS'FW!#BUC!'$PC!'#D~!'#D+!#m`~!#m`8!'ba&FX!vR2Y!#mK2!s$1!&~~~!&~~+pB0131p!&~lyB]!#E?%?Q1~f<f3!#m_&4Q1~f>f!,C#%xf5f>O2Q1wf6f:O!&~v0=!#Eu$Zf@!+yf$!'rA%fAQ1hf>f!5Sx$!#?6$7!sF$:!$aL'22fEO2SF[fI!s:+1sfE!+l:$!sH&DO2SF\QF\!s6&C!#[=&fBO2SF]QF]!t^'hf?!tT$AO!sC$!#Fia!#G/~!#G/-!'#WR!#G;$}O2QEz!$/,$2C!#rz$E{!#Gl3d!#GvG!'#[A!#^\+!#H,,fOfPfcp+02k!'Mj$6p+02bp+03?!#H8$+03L!#H=R!#Fo$!'#p~!'#p~!'#p4E!&<X-!'#o%!#HK,1hQF!$f#&OO2eOM!&xwFYQDOp!,ZB$!'#wL1Q!'#o$!%=T/F!5jI'<QF^!%=T+F_!'#lj3?!&fc5Q2@O1SF`f2O3SFa!&F]0!2sm2QF!$k/%SFb!$T#11Q>OO2Q!s>1Bh!s7%!&~\f8AO3SFcO!&~T<!%951!&Z|/p!&~CUZQDTp+01B!xJ9F!1be%Fd!&~C&Fe!wje@!wj4F`f3O3SFf!wb2!2ig1QF!2wS&Fg!wJ/>nQ!s71Bp!s7%!&}5f8RO3SFh!w[,SFi!w^&SFj!wa,!,sa1!wa>!$L8%?p+03>p+03=!$R9\d!$R91<!$R92!22k'!$?B%!$R9+<!$FC$dO2SFkO!|&$l!$Up=1~QF!&4U/!$OI7F!/`Z0Q1_!s9$!$M{0f!&}PA\!zT&!0UO$Q!z2gB!z275O3SFm!z2C!&6r%SFn!z23n!z23n!z2%FjQ!%:&/!xz8!uv>]!uv&E!}L12Q!}>+!tG&!&^~\3C!v/76O3SFo!v/2!2n?1QF!4\T%SFp!#5w12!+|7$!s>1B|!s7%!v6%!s:&}Q1Sf_f1O2SFq!|FC!|>&C!x6$p+03A!|>]h!|>2@!|>3@!|>/h!|>/@!|>%hO2SFr!|>%s!|>Br!|>Es!|>5s!|>7!y=6_!y=&!0\j14!y=3!&{{]3E!y=78O3SFt!y=1C5!y=3!,1\%SF!2ll/>{Q!s71C6!s7%!|F&g!xz;!uv5`!uv&H!uv15QFd!&zWj3F!&zW3F`f9O3SFv!|52!2o21QF!'40%SFw!ue/?3Q!s71C:!s7%!uv&i!uv9!{j&G!tb$!w_%!{j\l!{j2D!{j3D!{j/l!{j/D!{j%lO2SFx!{j%y!{jBx!{jEy!{j5y!{j6!xl1b!xl&J!xl17QFd!&yg/!&y$]3I!&y$3F`f<O3SF!'3G1CA!xl3!'3@&F!'2l/?@Q!s71CB!s7%!xl&n!xl;1Q!&vx]3J!&vx3F`f=O3SF|!u>1!2kg2QF!-0r%SF!-M0/?HQ!s71CF!s7%!u>&p!u>7!{&&Kp!#Nn&I!{&\20!{&2H!{&3H!{&-20!{&/H!$5'$0O2SF~!{&$G0!{&B~!{&DG0!{&4G0!{&6!&uI]3M!&uI3F`f@O3SG1!zL2M!x42!sG$2O1SG2!x40SQ!s71CN!s7%!x4&u!x49!u6[N!&t$3F`fAO3SG!&n11!2hY2QG!&cJ&G!'5V/?YQ!s71CQ!s7%!u6&w!u65!zB&O!t^$!vs%!zB\4!zB2L!zB3L!zB/4!zB/L!zB%4O2SG5!zB%6!zBAG5!zBE6!zB56!zB6!x+YP!&s83F`!&s44!2d02!sQ,!&s%+G!3IJ2@!#Df$!s>1CV!s7%!x:&z!x:7!sR+X!tD;!&qx+G8!tD2A!-;j$G9Q!sA1CY!s7%!#F/-!&q-$n!&i<>3Sp+03Rp+03Q!yj]8!yj2P!yj3P!yj/8!yj/P!yj%8O2SG:!yj%;!yjB:!yjE;!yj5;!yj7!vt'C!&i\<F`!&qE=!,Gi%!s\8!&qA+G<!wp0_Q!s7$!wp/!-1h$q!&hsEE!tB@!&pF+G=!tB0aQ!s7$!tB/!-1c$r!&h6<3Wp+03Vp+03U!y2]<!y22T!y23T!y2/<!y2/T!y2%<O2SG>!y2%?!y2B>!y2E?!y25?!y2?G!w8@!&od7!&oZ9F`!&oV/!wS0cQ1Sfu!&h4@!&nX9F`!&nT/!s}0lQ1Sfv!&gx:3!wG$Zp+03Y!xP]@!xP2!,q023X!xP/@!xP/!%d8$2@O2SG@!xP%A!xPB@!xPEA!xP5A!xP<!&mv9F`!&mr/!#6U/1Q1Sfy!vs6!%$k-!v0/[!v03[!v0/C!v0/!%`1$2CO2SGBO2SGC!%$D,2CO1O1O2SGDQ!%,2'_p+03^p+03]!x2]D!x22!,oV23\!u$/D!u$/!%`z$2DO2SGEO2SGFO3SGG!x5BE!s7-SGH!x8+SG!'=-&FG!x$$G!x$3pB!%2{0GCO1SGJ!v/N!t1+1h!yI'F!w+/!-B8$!u%/!%3=9!&h\1F`!v~,!v{/CO1QGCO3SGK!v/=!-1k-SGLO2SGM!&hf0:I!&h_-9!u1'M!u1%F`O1SGNO2SGO!$`}%F`Q!sj$!&jr'!#M>/GO!{B&!u<>GG!u#9GHO2SGP!&jV3O!#6&$!tu-6!tu'PO1Q!tm%Q!tm-P!&jI0N!#6j3GQ!ttE!w2/!%cP13!%cP23!%cP-2E!{//!%fT$2!{&$!%6;$!ws<!':j/2SGS!v$4P!&mX33!v$'S!v$+T!v$-S!v$1O!sf%!v$/T!v$9!un%F!un2^!un3^!un/F!un/!%dr$2F!uA%U!z32!2m:0hf0!u2$O2O1SGV!uS+2!uS'U!|W/F!#4]&!$hO/!tz$!t6$!uf-P!&[h6GW!t;+!un;G!un2_!un3_!un/G!un/!%f8$2G!un%X!x14R!#IW%!u\6X!u\/G!u\'Y!u\0GO1Q!s|$!&wK/!#?23hQGY!u\DH!u\2!,z'23`!u\/H!u\/!%h$$2H!u\%Z!u\1Cz!uU8Z!uU/H!uU'[!uU0HO1Q!su$!uU-R!zs41hQG[!uU5!t'+IO!&`r/!2o11!#7E%p+03b!-FW%EK!sq'!u''!sm$Q;{!s-%!%;B1a!#>I/SG!wD$!%;B%2IQG\O3SG]eQG]!$lwqmO1O!&T;23!&C}'!$e#1!/<y%!#?2'0!&T;640!&T;L4!,jH$G!2R,1!$gCm49!uB94:!uB/!&a0Q4@!&G//4!30S'!s0%!&G/P2hfNp+03P!w$$!&a0~!&a0~!&a0`Cv!|^;!%ro$2I!|a0!}T3JO!'#v4!#4o5!s{+c!}[@J!}[&J!}[3!0n;1G_!}[/JQG_O3SG`eQG`!}[rn!}[7o!{?-!|O0!}L91!}LN!#6G%a!}L}:!}L:;!}L_A!}L1!1Ww'!s0%!}LRi!}L%Qp+040!'#x~!'#x~!'#xe!|V?!%yW$2J!}S@K!}S1!&lI4!st'd!}L@K!}L&!,}|23!0uu1Gb!}L/KQGbO3SGceQGc!}Lro!}L6!#:o$!}L'a!}LD2!}LN2!uV%d!}L};!}L:<!}L_B!}L1B!}L+B!}LV!,s-$3Rp+041!'$5~!'$5~!'$5e!#F>5!#:|-!}-%!}L6E!-0',!%6H0!sh/!&&H$2MO2SGe!'$:4!wj,;!&'O+!}M3!-0K1Gf!}M/LQGfO3SGgeQGg!}Mq!}8&!}M21!}M/d!}MD3!}MN3!uV%h!}M}!-0094=!}MN1!%5;V!%4q,!2GfDQ1NQ2:!2Gc1!%4Z-!%4U+!00=GSG!1o+$!#F6~!#F6c~!#:k=!{O$!#Z2/!}A<!-\u$!#<X=!&4B$2NO2SGj!}HZe!}H2k!}H/MQGkO3SGleQGl!}Hr1!}H72!}H/h!}HD4!}HN4!uV%m!}H}!,a`94!,a`0!{#~!{#k!-f@$!#[25e!zuJY!%FL$Gn!zx;!&6h$2OO2SGo!zxZ!14G1Gp!zx/NQGpO3SGqeQGq!zxr2!zx73!zx/m!zxD5!zxN5!uV%r!zx}!-'^94!-'^0Gs!z{~!z{lF4!zt3j!zt4g0!%w{$!6}+]U!0I?$3gO1!t3$!/8t/Gt!ze$!#cL&!{T,!sK-fYfM!%vg4GtO2O1SG!-Pm;!|S-!&E'$2P!#9D1SGvO1SGw!|]&_SGx!|I$=QGuO2SGyQGnf0!0`S'GuQGxQGy!}n%>\O2f!0`p-!$R3$;4O2SGz!tc3_!tU&!}r+_SG{!sa/20!sa&|Q!s?2i!s?&}!s?23G!s?&~!s?3!sX%QG{p+03cQG~p+03B!3@q&G}!v&$!3@j2!-S>$!y5$G|p!3AO$!sH1!':s,Gzfs!sE3!%Sh-SfY!tR$f<!sL3Fi!sL+!vW1!'<h9!y0'!x18SH!-QK+_f^Q:ef<!'<y2!t?%SH1!'<|5!zR$!su/2!#5p-OQH2O3SH3eSH4QH3!'=&|!#4g%H!-Qh246!#3u9!,w^2000SH6!#6<58!%Uc5H7!#6?;8!s~2!sU$8!#63PGs!'=6zD<Q<0O!,wpMD>f:Q<E!%rp5<!%,D3!'<X,H!2q}daQ!%+o'SH:!%'se!2r1+H!%E6C!';aD!';BD!taA!3&=$S!%'6I!%$\~!%$\,!,$EO!%sM\dQ!'<?%wO3SH!-VA'H=!sdAH<!'<q;!%%@~!%%@%!2a6&H>!'<qO1~f8f2O2O3SH?!/7Y$;yO2SH@Q6m!,sf$;rO!%#{$!-8-%<O2SHA!0NP+!%F|$2!'<q+QDL!sK%B!#51$HB!'<o~!'<oQSHCf!'<r/4!1w004!1w0&SHD!s8-!#_x$FO!,M8H!#U%'+02n!t5,!'<u$Op+045p+047p+04:!'<u~!'<u~!'<uUQ!#<UvH5QH6QH7Q!#:f{!|ZC!-3c?!s/%40Q!58o$!#:|I;!15j'!15u,4E!15u/HEO!,eF<!sZ'!17?$?!%Bv/!570,F>!sy1!2_fI!-IYE!3>|C!0aND!3>Dg!-JHe!,a;,!3<?2!0^u~!0^u%!%9_Gxf4f!,sT$f8f:O2SHGQ7!&Av%f3Q1hf;!%9m$!sB$!$BE$DJ!1IY&l!'Ma/;sQA}!#7Tc!#7Zf!0^w%f0Q!#730i!#7=4!0^x7!#X~+!#7I31_!s`&p!$R:%43!#7>'8p+049!#7>=!#f#&!&#qE!#7H~!#7H~!#7Hb!#Lk-3!#[l64!#[l-r!#[lC6!#[lM6!#LS4!#[in?!#Nr9@O!#n,K!%V6nFLO1SHIO2SHJ!#9v+!5LR$!&Bd8!%VD03qQHIO1SHKO2SHL!%VO'!%Vt+!#:c'1Q7TO3SHMO3!%V%cN!%V%IAjO!,WdFBLO4f?Q!%U~9!sZ/Al!,W=-!,X<0!#;BF!#OTg!%UH'7:!%UHK!%TsD!%T;gFU!tc$!%SwO!%SJD!%RuD!tiA!-e2'!0Q|$HNQ!1NrN!-EH[BZQAw!&D-gHN!#PW'!69XC!35n~!35n-!7<%'HP!suC!%V'r!#TM[FX!xb'FY!,V0<!#B~~!#B~/!%V:B!#87U!#TJ,<!#TJ$!/dz%~f>!s6$2!#Cv$!%U}%5!1fP$!%U},<f6!,Un%5!%UZ%1wfAQFZ!sN'f6fC!/^u%1wfB!,{1&1wQ22fFO2SHQfGO!%U},FO2fIO2QF[!s%&A{QF[!#;J$fDO2SHRQHR!#U[,hQ1hfAfB!%WN$SH!7hL%HSfD!#U`e!s+M!%V9~!%V9%f!%V,+4!2XA&!#F-1d!#F-J!%UsJ!#VW%!#G-&!#VW+3Vp!/vf%2ap+03Mp+03j!#F]07p!0~dE!#FaA!%V:-!#Fa~!#Fav!|}2!#B68sO2!#BG23!0\E$!#B8-!#TtA<!3L>-SHT!#@R'6F!3Ld-O4SHU!/:[f!%jk$w!-I#&:Q7iO3!%mhiYQ!-6x8!teC!5\n'!&UE'!-9e&!&UN$!s,%!#db%!#7V[Q!#6B70Q!7J0&1f4O!#6I%wQ2!-Wd'!#4X&3Q1~!1cl$!#63$!#4P3!#3N=f0Q2!':J,!#s~$h!#Q]&!s0%_!#u8+3Z!}5+O!7E|$BOK!'nL=ZQF_fV!%=}0!'g#,H0Q1sO2!'sb?!s%$7z!%]$2O1SH!1/7,H!1/7+SH!70z71Q!5Tw/HX!sc-X!sc-Y!'t=1V!%H]-0!$zf+!1-K%~QGv!#|/,!$/s$!sK+>PQG!%DP%!%Wt,FcO!'rP2!%W%:!y7$!'rP@[QFd!'k'=!#zE-i!#6{$QO2SH!%bN-SH[!wO/H!6IS%H\!s7'X!s7&]!'k[D!uH%K!#{h&!$$~5!tT,!$$~0H^!vg&i!vg6]Q1ZQH^!s<$!vl2h!vl&SH_Q!'kJ/!vd2!$vX%lp+03kp+03j!$ya\Q!$iB1i!$iB2!+lU'!ua'HZ!$~#,!$qI6H[!$~H6!vS-!$S<+!,P}%!sd/!vX1!un%!'qO<]QFdfY!yJHk!wt%S!t=2sO2QH\Q!y$4Y!y$W!t28O2SH`!uN&k!y$<`!y$'H_!|\,!%W?:!v#5^QFd!'jt21!v#9!'GM$2T!v#J!'k,/!0|A0!v#=!t28O2SHa!v#&l!v#6n!v#$a!v#5kQ!0L\1!%B$/40p+03op+03n!{o]U!{o2m!{o3m!{o/UO!$r3,!'Id$2UO2SHb!|'B1~QH!+}r/!|9>m!|9/U!|9;m!|96!%WK2Fd!2c4%!s:+3!y29!'J6$2V!y2J\!%[%4!wx%r!y2>o!t2%W!y24c!uH&o!y26{!y2$c!y24!,V4$c!%<Z8!|7&!0v^0!tg<4!'J]$!#:D$!tg0d!#hw%0!tg5!0w<$Hd!tg57Q!0H|1!%C/,44!#J''2!zq]Y!zq141!zq2!$KY$!zq'Y!zq-4!'L$$2YO2SHe!zqFe!zqI41!zq/Y!zq:!tf,!zq-!0si5!wl93!u1%[!wl4f!t+&!%=Y5!0t+$Hf!wl5JQ1Sfg!%C1B9L!t_>!'Ko$2\!t_4g!t_&4!t_6H!t_$g!t_5QQ!0Hn1!%CH'!#ox$7p+046!yK]]!yK25!yK35!yK/]!yK/!'MY$2]O2SHh!yKFh!yKJ5!yK/]!yK;5!yK6!vR&W!wd>!'Mt$2^!wd2!s{&6!wa6!0nM$!sq67!sq%_!sq2!x25bQ1Sfk!%D,@?Y!t5;!'N/$2`!t5DhQ!,om2!y?&<p+04;p+04:!y?]!'No14!'No24!'No-2!'No-4!'No$2aO2SHi!y?Fi!y?J9!y?/a!y?;!'\l<!0hZ%!w:6!'CM$2b!w:DwQ!,hj2g02J:SHjp+04?p+04>fAp+04=fjQ2]!w4K!%|314!%|324!%|3-2!%|3-4!%|3$2dO2SHkO2SHlO3SHm!w:B!%|6-SHnO2SHoO3SHp!wC;<!wC/d!#Q2$q!wF7!tx&SHrO2SHs!3Q>34>!3Q>$4=!#?y/p!%F#$W!s@,SHt!#@>'A!#@>,dQHsO1SHu!#@#<!,{w$SHvp+03J!tQ&!su,p+03>!,fl$!t:+wQ!sT$2^!sT'w!sT-2EQBjp+02!&3H$SHx!sT&=!sT'x!sT-1!&-R%!sT+y!sT%1C!sT'y!uO+nQFd!t}+zQHvff!%G4&dQHoO1SH{Q1N!#CY1oQFdf!,zZ1B!vA+f0!v8<SH|!s^&!$NO%df=!t&&Hz!w47H{!w+CO3e!tz$pO1SH}g02KOSH~!{V&!yk$I0O6!t3,HvO3eO6!s$'f9!,_j^AO<SI1eQ!s&-SI2f^!%b@X4!&6z$SI3fjQ1Q!uJ$O:SI4eQ!s&'!s~E!sc+sO1O:!&[m%!|C$!#^R&=Q!0qA$!'oM$g02LYSI5!$Z&%2P0!}46=!01{%I6!}#5!,oQ%SI7O3O!$bT'!$Z&,!#;`8!#3>+!~i/I8!~#1SI9O1Q!$UH0!tzEp+02eO2SI:!t}>;!t}-_Q!'S31I9!t57I8!#3k1I<O3SI=Q!'S/34<!$V30I>O!$V3,dQI>O3SI?eSI@QI?!$0:q!'+7$IA!$0=2!'Ko94!'Ko6IB!$0O5!'Ko6IC!$0R;!'Ko6ID!$0Un!'Ko94!'Ko0IE!$w_D!s%/!$wk2!#k_-!#ia?!&W%,!'@''>CQ4uO3SIFO3Q7iO3!'@O0!sY$IF!#kl2!#ivk!|+%f!}2$!/5q$SIG!3qb&!s>$~QIG!#j8&!wk$!#i\>!{e%[!{C-p!&5a$i!s>&!|=$!2>^/!#ry~!#ryw!vU$I9QI=O3eO8Q!,c2$JO2SIHf5O6QHq!%5>%dQ!}ukIAQIBQICQ!|-e!{TD!%2\3!'BE'II!s8-!#4v$!&r0R!x}$!%2_$kp+04J!%2_~!%2_~!%2_WSIJ!$pH'IH!#:K3Hr!#9j$SIKeQ!s&'!sT<<Y!#E@$I!%lW$!'@['1hQ1iQHo!'nE%SIMQ!#=p0>\O2SIN!%[w,SIO!sc1lO1QHqO2SIP!sc,I!5oW0hf0!t/&!%^v%!#=p,!#?82!sa3QI6!sb&R!sb5!yU,!sf>:!#?W$S!se/f1QEK!$zc/!}6~!}6^!$w~~!$w~`SIT!#4o$!zg-G9!wB3P!x&&U!wC%e!yI$mO1SIV!%ZV/dO1QHlO3SIW!st>V!st&X!st+!sO6IM!t:/pO1SI!%^A&!#I>'Z!t3;i!|7&[!sj'!y}%!#L%$!#SA%y!0E51SI\!$sc'fn!0i@$I]Q!$sc;!#E-/^!#Cb/_!#Dv+SI`!$ta/Z!$ta$I`fsQI]fQQ6wQ!$sl%9uf0!$t63h!#V6%!u_'!1<H$Hn!#3<$aeQIae!sA1{!uh%H}QI0!s]3u!#3=/k!#O7$Ib!#351;!'N%-I!,[P%!vE,c!sf-lO1SIdQIc!vY/;9O2SIe!vY3h!3ua,!#HD&!vE,f!vE2!sk%gQ!s?12E!s?&h!s?23>!s?&i!s?3\!s?&j!s?24!sX%QIfp+045QIjp+03W!3x0&Ii!xK$!5;02!0OO%Ik!wZ$Ihp+01d!sK3!${:$SIl!sK%gp+01I!sK3!'S-%Im!sK%efQ!sH3!${<,1SfA!u>&nf0!sO4!y<3In!w8/Id!|Y+k!}m&og02MaSIp!}r7q!sn;o!}g1!sD2b!t4/!}g$rQ!t/%!}g+s!t$:1k!}g&t!}g11o!za&u!za3?!za$!}v1v!s\-!zW$wQIv!zW0?O2SIx!zW3o!zO'!zM-y!zM3!sa$zQ!s?12E!s?&{!s?23>!s?&|!s?3\!s?&}!s?24!sX%QIyp+044QI}!zM&!3}A$I|!zM&!5@k0!zM'!'Yc$I{!zM&!sK1!zM&J0!sK%z!zM&!sK1!zM&J!#4:$IxfQ!sH3!zM4?O2SJ2f0!sO4!zM3J2Q1ZQIw!y5&o!zC%J3g02NjSJ4!zC6J5!sd2J3!z9/!sx&u!sx,pO1SJ6Q!ss%!z/'J7!sl21o!z#%J8!y}0r!y}%J9!y}3E!y}5J:!s\-lO1SJ;Q!s:&!y}'EO2SJ<!y}3r!y}5J=!y}3!sa$>Q!s?12E!s?&?!s?23>!s?&@!s?3\!s?&A!s?24!sX%QJ=p+043QJA!y}&!4&>$J@!y}&!5E~0!y}&JB!xC$J?!y}&!sK1!y}'!4Ta$J>!y}&!sK1!y}'D!sK%<fQ!sH3!y}4!u>$Ef0!sO4!y}4E!y?$;!y'&r!y}&Fg02P5SJG!y}7H!sd3F!y}0!s:%9!sx,!y}$IQ!ss%!y}+J!sl21r!y}&K!y},!y3'KO2SJ!5I?44@!5I?0JM!y13!s_$NQ!s?12E!s?&O!s?23>!s?&P!s?3\!s?&Q!s?24!sX%QJMp+042QJQ!y1&!4-C$JP!y1&!5JD0!y1'R!x?%O!y1&!sK1!y1'S!sK%N!y1&!sK1!y1'T!sK%LfQ!sH3!y14!u>$Uf0!sO4!y14U!uZ&?!w+&SJVeQ!s&/!wi/RO2SJW!wi8!5L=-JX!wi3!s_$YQ!s?12E!s?&Z!s?23>!s?&[!s?3\!s?&\!s?24!sX%QJXp+041QJ\!wi&!41?$J[!wi&!5MB0!wi']!vw%Z!wi&!sK1!wi'^!sK%Y!wi&!sK1!wi'_!sK%WfQ!sH3!wi4!u>$`f0!sO4!wi4`!wi,!w+$SJaeQ!s&/6!#I;,21Q2:Q7J!$?'%dSJb!#Obk!%;v:!1E~%!#dr0K!#bP9L!#dr4!#do5M!$n@MM!#dl4!#QEP!u,/S!u,:T!t3/!%$YFQH>Q!%-}3!,am$!#\+K!%-k?3C!s{,!$W:$!s4$J!w'$p+04O!%-k~!%-k~!%-kV2!$^L&Hn!x-%Hn!%4w%SJceQJc!4'1,H{!sI&{!45,'!#O|&!sJ,u!sJ&u!sJ+!|u%I!9eI$2Q@SJdQ28f!#pi9!#|s+e!$%8:!#pp&JeQ1d!$#bDe!$#b1=!$#b2!-d:'!#T,%QI^O2SJfO3SJg!$#N=I_O2SJhO3SJiO1SJjO4!#\t/!#3`$!ud$!#^U%Jh!#_:&JkQJef0!sX2!#^k$!sX%IQQJeQI_!sI1p!#^U&!sK&RQI7!sK4!#^>/!sO&SQI;!sO/!#h#~!#h#y!'jlP46!$yJ;7PO3SJl!,^X6O!+='W!0@b-JmO4f4!+<=$!+<q7F=f<QEt!$xR7Eu!$x-H!%I1E!+:B+w!$_DiO!v]$0O2SJn!$u0O!'gQ<7dO7SJ!$s-au!#uH+6!$zT&4cQJn!$b6k!8CH$g!$c&lJn!srJ!'jCf!/r>D!$um~!$um,!wa%FX!#zO$J!/PW&!saAJpQ4g!$vP+!$vM:!'kh~!'kh,!$u~J!$uu+:!$uu&w!6b2$Q21Q<!/^E$J!%:[&6Q1hf=!/qo$!+;7%Q!%KT,>!/qR-A|!/K}%2!%KT,1hQFFf=O2SJr!t%%!4AM%JsQJrO2!%;0~!%;0Q!'kt%f0!#CV:!5PFN!#~h>fNp+04H!#Cc'M!#Cc%!2sDO!'l#8!#Cl~!#Clv!#>B%8QI<QHnO4eQEKQ!#q`/!sH&UQHr!sH&IVQIW!s@,X!s@,!s8&M!s8${O4!#D5+IYQIZ!sZ,[QILQHuO4!#D3'uQ!#N&'!1lF$!#JI%QJ!/:C%!#N>&!sW&!#_$$!{P,oQJhO1SJt!{D&t!sh%f0O2SJu!se4Iw!t><g!t>9;!t>4fO1SJv!t>&vQ!t4/p+03l!sT,Iw!sL%Iw!t6&J;!t1%eQJFQJHO6QJ3QJ5!#GV-J3!t$&3!sZ'F!sZ'!s~,!#Gz%Iu!sJ'9!s~+IQJ!x,$6QJ7!s~08!s~&8!sZ'K!sZ'!vx2!:-J'3!uO,SJw!v/,Jwp+03k!t&-!:-O%J;!4N1&!uV+!sJ,F!sJ&F!sJ+!sB,!9h}%J9!sf,!u>&!sJ,K!sJ&K!sJ+!xA&b!wh-!4No%f!3ZL%0!4Nm%!u;'x!sZ'dQJxp!$lx$!s_0QId!s`$QId!4Or'IoQIq!tY,!sP+o!sP&o!4PD:Ib!sH&b!sr,rQIs!sr6t!sP&t!sP+!#M;'F<!#J&/1wQ20QIQ!zf1!#I|'!sE&R!{,2!$%6/!sI%S!sI+!#Ip~!#Ip~!#IpB!%k-4!s/%!3za-!%WFO!#Ij5!%Ve$SJyf4Q7]!#IX:7Zf;Q7Y!%C+=7V!3fg2!#Ija!+]--4S!%$>-!#H&cg!%jBL!+2TD!0{=D!+[s~!+[s,!'k_'!#Gd~!#Gd6!%,bDIF!%,A,!#Ff~!#Ff5!#F`IRQ!5oD$~f9!'lS,f:O2SJzQ1w!3SU$QJq!-$T&XQ<N!3:0%1wf:QJrO2!#Ec~!#EcI!#E]=!#b5Ui!#FA+!$?H,!#EX%!%9}[!#b=~!#b=~12w!#E=3!#:'%UO2!#E7+!s:&XO!03v'IM!sF$!#D{%!s:&[!#b&1Q!%Cl$0QJjO2!+2i-!sJ%!$6Z%wQ1hQJk!#>`$!sJ3!#<Q'1hQIQQI_!sK6!#<Y-1hQIR!sM9!#<a21hQIS!sQ4!$H\~!$H\z!~Y2!$Q2>!#73V!$Pw'!0H?2!#60I!%T}$X!#;A&!s+%u!%U4%w!#>&$!0I=/!$Qri!z;%f3!5DE'!xa$G!$=$$f4f2O!3b0%f5!#5@,!$QsAO!#nY+!$Qv;+04?O!9Y\$!~r~!~r~!~r61hQIU!#nA%O!~z21hQIX!sB/!s:&M!#nN%!s:$!#Q72!sJ&[!#nN%OO2eOIi354Hfr!xX$35i362E!%R+$6!4ksC373E!y#%37!4kMC383HK!t4%8!t$E94Hms!sT%9!t%E:2R!sR%:!t$7!4lK$!w-$ri3;2D9pB213;i3<2D1!s2$<i3=3D13!s3$=!sE%!s?%!s8M!%;h%!'3=$!$#F$!$vFOGK!#pd=GL!$u:'SJ{!#s'+GD!sL0J!#qi$!s$$!5^w&GKO1SJ|Q!5^u%hp!'3V,O6Q1i!sH&}!$JC/!sH-!uNJ!te/J}!te/J|!te2i3>4Hfr!00-$>!s+$;!xTC!sL$<!4rrF3=!yHE?3HM!tM%?!zKE@3HK!sS%@!sSEA4Hms!sT%A!tVEB2m!sR%B!zx?!sR%C2R!sR%C!{LED2f2!zU$D!$T&2!&@u1!3#F0SJ~O!,=q,aQJ~O3SK0eSK1QK0!&lUq!5KJ$K!&v~3!&0f'!$%m0!+oi$!#GH0SK3!$'w43H!$ih5K4!$'z/!+p?/!sF$5!$iYm3Q!u9:!,L9$K!1mf'SK7!&Ov~!&OvdEFQ;~QEEQ!xokK2QK3QK4Q!w7eK7!&DwtJl!#Xo+!%uD$!#Xd:!&D9D!%s6D!&C7D!%rYD!&CYf!%n5f!%m`g!&C/e!&BLH!5|T3!#VQ~!#VQ/!%m6NH?QH@QJzQ7qQ!-Wc+!#V5,!#uE/~!+ax%K8f=O2SK!#gx%K9!5|Ib!s+/!&B&g!$:$0!'U5$Q!,2_'X!&zv/!s5$!#:K$X!#W$T2@!t2,fNf`p+02hp!'yI&I!&1a~!&1a~!&1a_O2!#C\'!,[X$p+03!%=LEEGO3SK:!%7S-ELQEV!#EK5K:O1!#EH%!s_&!#EA$!s>%@!s>1!tYJE!/k6,E!/k6%E!/AF'!tM,!,jS$EGO2Q!5}5$EG!#:\~!#:\E1!,/-x!#ddC!8L010O1!#iwK!&z?,!5tQ&!&zCDF;Q1xf1Q3ZO2Q!4?s%!$'7+!#w{$f3!#4<>!,0S4e!}@+!&{--!tO%!}4%!$Cn~!$CnF!,0`&!$B1-!-%P,!5nr8EH!sM%EH!5nr/3E3C!#9T$3Ei3F3C!#Sf%F!4_Y1!#Ji5G2C!s_%G!#KkDH2C!#Ji$H!sR?!5nm63!$@y$[i3I3Hw2!s9$I!4`r&E3!u{0RQ26QD}!-+$<U!-+$4!$qo&2!%c]$1SO2SK;!-+6,!s3$O2g02R!,ght2!04[%p!+Lv-p!4gb%!$Fm,2l!$Fm12!+C3'!sT%2QE5O!/#?$!%;M-ip!-+a/!sM$fIfAfd!/#]%o!/#],ft!'Wx%!,g{?!-'~,O2O1SK<!$XI&fNQ!--X$NO2f8Q8NQ!,C5$!5kA%!#Oo02!5#31K=!#Oo-TQK=O3SK>eSK?QK>!$Tn|!,sZ$!#Ox2!';E93<O!$TnE3=!$TnL3=O!$Tnl3C!u,:!4zq/!&j1k!#L;@!1c1R7Zf3!#}d&!#~,2!8g+2<!4fR17W!:]Y/!sC'Ak!#}vT!/#df!/#7E!#<8>;vQ4RQ!0opK!1yzE!,`M<!6NG-!-|l-!#{%~!#{%%B012^SK@!&9oK!$Bl%>4O3QDHQF!,#M$~!14{%!14s+?!s0$fAQ1xf5!1Zg&!$BR$<N!&g'2K8O2SKAQ1xQK8!&f|h!~#'!#{_e!#L+$SKB!#L/1K!#L/0K!%<I&KC!s8-!#L2$KO!%<IG!&7f-p!0<3$!t8'!$_F$op+02[fOp+03:!#Gf$!$BZ~!$BZ~!$BZU!#9|4!#9v-!#:0%!#bmQ8!#9p6!'c'93:!#9pG;!#9pM;!#9p6!#bplD!u?:E!#:&0!#9|3!4I_U!s%2!&VCD!%PA$!&V=&HJQ7Q!&W&;HL!s/&7SQ!8|$9!$9oK@QAjO4f@!s='D!s1,:Q1Nf@O2f@!#:P0!&Vv<Af@QAlO!&VqD!$:M&BM!t'1!1/T>?!,HS-!tt,!sn%K!#<E-!u#3!$;Ig!/=d'!#QI`wQ4g!1$y+!#=M~1N!&Xw+4wO3SKD!#=[O!$&=EBT!t$$!s}P!1-wg7:QApO!10x,2UO2SKE!uQg!&Xl$!6fGL!,K5<w!sd\BZQBX!sdE!&X[~!&X[+!1//b!$1@&KEO3Q!8{[-!s}D!4T}C!'-T~!'-T,Ex!u$+!sS?ExQ!8~2HO!#FS~!#FS0!&YY5i3J5__x1!$+^$JpB!&Yha!$C=/=f9!$C=&3f?!#^,$;!s/%wQ1~fAf5!&Y3'Q1hQ1~Q7ufA!10;$!&Ye&BQ1hf=f>O2!sN'f7fD!,1%+Cf8!&Yk-G!10W%!#\M%s!s7$JO2QHQ!s%&F\Q1xQ1hf>fC!9#^%!#>F$!th$!&Yv3!tO%C!&Ye$SK!$Vq%KF!9#\t!s+G!&Y}}3JpB!&Z'7!#Hr$}O2Q!#I60d!#I@4!&y3@!&Z46Q1O!#IO2i!st&p,2P0!#IT31fp+02Rp+02op!-UF&!#Ih&!4Yke!#H9$!#I}-U!#HW,!#o/~!#o/dJ!&NY=JQDQfq!%zM0!&H5,E6!%yZ%WQ!&Q,3q!&>a-!&Q,2p,!-[d3>PQK<!&M23!,-K'Fc!,,i3EQ1SfL!&>@:!$FY%!&Q1@KQDU!4;r2!uV/7!%|2<r!uV;K!uV/SKG!uY-]!#b[7!-ej+!%O:$!uy9\QFhO3SKH!u|&SKIQ!4Vf/!&P;81p!-h9>E8!tC&!&M~:MQDUft!v?=:!v?=t!v?4!v&E!-fH,!v&,KI!x`,!8^r1!&M/=NQDUfu!u01!&M/,E;!u0=u!u0/!&Lh2!zy7n!uB8!-gL+!uB7kQ!4LO1!+gL0!-gd@E=!w~-!un1PQDUfw!un1!&Ik1d!s}$!tl%[O!&I]=w!v#/!&I]2!v#7{!v#8!-fP+!v#690Q!8Xq1!&I9>!tC6?!/y>7!-fv,!tC77Q?!+d|<!-g9@EA!wB-!&F<3!to7@!to8!-e6+!to7JQ9!1;C5!t;-L!t;:H!t;8!-dy+!t;7QQ!49$1!+at+!-]J@EP!v&-!ss&W!tg:S!tg8!,7p+!tg7b!,>t5!sy-Y!sy8!%h=$1e!sy9h!&c13!u`&Ap+03@p+03?!$'MA!#t}$f!#t}03>!&V72!-p7'!sT%!&V7,>!tp%f!tp$!&A[2!vp4!&@L4!u]$?!sk%g!u]9w!&\23QHjp+03Dp+03Cf!ud$Bp!3qx&!uU5i!uU2!3{,23A!uU/i!uU/A!th%iO2SKJO2SKKO3SKL!u^2SKM!&>a33C!&>a$3!,C[0p!/2s$W!s@,SKN!&:S61dQKMO1SKO!#5';!ui%!sj%Pp+02O!tT&!sx,p+02C!&>d$!t=+QQ!sT$1c!sT'Q!sT-1J!&>d$!t#+R!sT&B!sT'R!t|+^QDU!sQ/SQKPf!7{l$N!u6$KO1SKTQ!&>93_!s_&!,611BQH|!s=,!#zV%!&=s+KS!vF7KT!v>FO!&=v$KLO1SKUQ!&=q$!y3,!xD%V!&=x'!u@$!&=x,QI2fy!+x?YD!&<}$KW!t\%1Q!tT$O:SKXeQ!s&'!t%E!sf/M!&='+=!#4P+Q1!&;#=!zh&3SKYO1SKZ!#~S&!&:Q1!sY$QKY!&:&43!+i:0SK[O!#~O,iQK[O3SK\eSK]QK\!$O@q!3r:$K^!#kT2N!#i;9O!#kT4SK_!#kW5P!$O@6`!#kZ;P!#kZ4SKa!#k]n!0Jk93!0Jk/SKb!+2c`!$87B!&9R-Y!&9GI!#XJ+0!$mI$22!&8[+f!{v%!5Z/%!&7y~!&7y~Q1N!|/'!&7{$!&7q%!#:F$IHQKZO3SKceQ!s&'!s@+!&1M5!#8+$d!&1M6KK!-r8-iO1O1SKeO2SKfQ!&1;&!},%1!&/b;!#<H$B!&HB%K!4<x%!#6Q%1QKe!&9u$1iQ!}hkK^QK_QK`Q!{ye!{GC!$/#Y!%-,-!'0LM!#qe/!$/+%!$-C&<Cf;Q>9!#rD5>7f;!5n`$!$/X5^!#qBH!3CtD!'^?E!#o|H!7>G%!2fCK!$-V[BZQ7d!t--!3B#&O!$-T~!$-T/!$-QP0QAbO3QA!81o$~f;f!$sw%QJ!9ex,!1og%!0+?+!7Pp$4~!#9{-!s+V!$,~m!#cY-`!#cY%SKh!$,~+`!$,~'i!s8-!sW-[!s0+!$-0TH!%'4$0f!su$Op+03Q!-^Y^!$S'~!$S'wSKjO!&:~;!#7T$AO1Q!#86$!8|Q$3SKleQKl!&;48Kf!sK%eQ1i!#FY%m!-^V/!#FY+n!tH;i!#9}%!&1\'!#9}$KTQ!&:x-^!0ED>3B!#M:$jO2SKp!#9['_fNfIO1!&:@7KH!#P&%!&9a0KJ!uj%qeQKq!&:@0KT!tm%KUQKV!s]3O!#<0/k!#K>%r!&9X/^!&5`$KsQ1!&9X<3!/>h&!%x<&Kt!sh+!#M2$!sk%uQ!s?12C!s?&v!s?3a!s?&w!s?23!sX%QKtp+03:QKwp+02\!&9?&Kv!vp$Q;9Q!&9+%Kufh!s5$!&8n$KsfM!s5$!&8X%!&8/5!w'4!&6=2p!#RX,3SKxeQKx!&7M8Kr!z$+k!z$&yQ!&8V,!z$-z!t=<!z$&{!z$11o!wu&|!&6v/^!&30$K}!wu3o!wm'!wk-~!wk3?O2SL0Q!s?12C!s?&1!s?3a!s?&2!s?23!sX%QK~p+039QL2!wk&!&6]$L!{]%Q;?Q!&6J%L0fhQ;?Q!&64%K}fM!s5$1!%|%$!&5M5!wk4!&3y&!wc'1O3SL3eQL!&4u1K|!wW&o!wW%L4Q!&5j,!wW,L!&5j21o!wO%L6!wM0r!wM%L7!&4F/^!&0X$L8!wM3r!wM5L9!wM3!sa$:Q!s?12C!s?&;!s?3a!s?&<!s?23!sX%QL!#cS$QL<!wM&!&4,$L;!wM&EQ!&3r%L:fh!s5$!&3\$L8fM!s5$!&3F%!&2u5!wM5E!u],!wM+=eQL=!&2E0L7!wM&r!wM&>Q!&3:,!wM-?!t%4!wM&@O!&2L0^!&-`$LA!w90!u~$E!&2L0LB!s\&<uQ!s2+!w&+!sk$C!s?3a!s?&D!s?23!sX%QLBp+037QLD!w&&!&1~$LC!w&&KQ!&1k%<ufh!s5$!&1U$LAfM!s5$!&1?%!&0n5!w&5!&0n%3D!&0n&LEeQ!s&/!v3/RO2SLF!v38!&0n-L!8Y\&<}QLG!v33!sk$H!s?3a!s?&I!s?23!sX%QLGp+036QLI!v3&!&0H$LH!v3&RQ!&05%<}fh!s5$!&/w$LFfM!s5$!&/a%!&/85!v35`!v3,!&/8$LJeQ!s&/6!#=8&Jb!#Nyk!$Y4:!6oP$!#Yl1P!#WJ9QO!$FBFR!$FBAK6!$X}jX!tv:YO!$X}QQK@Q!$Nb3!4n2$!#GP0!#GF_!s~,!/#<$Dp!#GUb!$NP~!$NP~!&-r/KJ!$38%J!&-r&LKeQLK!%c2,KT!sI&T!&-N'!#DV&!sJ,O!sJ&O!&-r1KfQ!&&_&f!#dW'!&-2+!#7n$j!#mX1B!#mX2!/\Q'!#G0%QKpO2SLLO3SLMO1SLN!&++1!#j5$!&,N-LL!#[;-!9kW$2SL!/$5'!&,_2p!#[G&!sk%Kg!u3+Kp!sP+!#Zz~!#Zzy!#T-+!#cI2!3,Oa!$__$!2NX5!%{r\Y!$@ZG!#d{%YQ;v!$H6%!/A&+!#XBN!v8,!#W0$0f1O2f2!$=U,!#tF$!$>L$22Q;yO!6/YD!1_9$!#4,-d!3-7~!3-7~!%vF,!#SZ-!#Bh$!#wV'QKJO4eQKeQKj!%u^'Kk!sE0SLPeQLP!%vF&Kf!sD,T!sc$!#3f%KmQKn!sk,oQKdQKO!%vK+K|Q!%u39L!&By%O!%WI0L!+v]$!$Av'o!~v$SLQ!#4m$LQ!%u331!sT/!uh&!sS%!s5+!#;E/!4{$&2SLReQLR!#6G-!<WC%K|!sX&L7!sQ%eQL>QL?O6QL4QL!%us/L6!th&6!sZ'@!sZ'!uH+!%tL$0!tw-r!tw1!s5'!%sN%SLSeQLS!th-L7!t4&7!%sq'!t`'!sJ,@!sJ&@!%t=1Kr!%sa$2!:GO'!7Dc/!tV'w!s5,!%rQ%SLTeQLT!%sL3K!+PX%Kr!%rz'KyQKz!%sL4K!0-G%K{!%sL1Kf!%sL'!#7o'1wQ20QKg!y%+!#k`~!#k`~!#k`E!s%%!$sg:3{!-fC8!$_qK=Q4D!3Up06Q!3Vc$!/S9F=QBP!$_#:!t/,!s6$Jm!3V<T!$^`E!-~QK!-}|D!t<@!$]^$!+5uK!%sBD!-~QD!+4O=!3/2-!-}0-!$U0~!$U02!$TmY!$Td%FCO3!$ti+=!$ti'!-|^$1wQ22!-\\&SLUQ!#mU'!-^F%QA{!s%$|!%q=+;Q7uO!$tb~!$tbP!3PR5f0QKhQ!#mJw!#=Z%`!%qe,!#M$%Mp!#M,[!#?i$!$tW~!$tW}!#@C%!#8y%kO2SLVeQLV!%qM&KfO2e!#?}'!s:&o!#L]2!$[N$0QLNO!%p55!#Kb$!#Dt$LOf!%qM6!#:R-1hQKgQKp!sM1!#K@~!#K@~!s%'!#KC2!#8=$!+/a$;!#82b!$0+'!$l`%!&$w5!$l#EkQB@!sf2!#6$T!uk0!y-&!%p#&!xL&>EQBC!%pR$!#3R@f!%p,+!,e}'!}y,p+03D!'Bt~!'Bt~!}431hQKk!#WC%OO2SLWeQLW!%o_&Kf!#W;%O!#W3-!}L-1hQKo!#W;%!%o_$pB013!%A<$6!%g}G7!sLH8!sLH9!%ieG!%o5C!s+$!%B|5p!%Bu'!6k4;p+01Cf?O!7dP/i3K4Hfr!2tv$Ki3L3C!7`c$3L!%iBDM3C!7`c$3M!sSEN3HK!t5%N!vOH4!syEO2R!sx%O!%j>DP2B!%rd$Pi3Q3B!%rX%Qi3R3B2!%jX$!zr$3!{8$3!{2$3R!$Nl$2Lp+02Kp+02!59H>!#<\+C!0^@;Cq!$K_2LX!%Gi-!1oM%!0]V5LY!%Rk+LYO1Q1_!s-$!sG%QLX!0NH8SLZeQLZei3S4Hfr3!vN$Si3T2B!$p`$T!zWHP!wzHQ!sLHR!%KuDU3HM!ty%U!sSEV3HK!sS%V!sSEW4Hms!sT%W!yxEX2m!sR%X!yx?!sR%Y2R!sR%Y!zLEZ2f!%y~$ZQ@dQ;~Q@!$ID21!,_21L!$ID'fJQL[O3SL\eSL]QL!$IAq1!612$L!$IA22!,_5-!#X<,!2I?&!#G0-SL!$IA52!,_G5SL!$IA0A!#nY1SL!$I2n2!%Jt92!%Jt/SL!#T/f!1IQ,!1H;D!%Fr~!%Fr+!%mNO<!#P%~!#P%&!#OoNDGQDHQ!1C1$!1Bu7!1Ba'!%irg!%ilu2B!|h%c!#_w'2!,eg&SLd!s8-!%TN$!,ejRfi!t5,fNfep!1Bf&1p+023!&|}~!&|}~!&|}UO2!8fF'!4w1$p+01d!#=PG@jO!1-NBJ!4~I%SLe!#=b3f!#=b4@j!#=b5g!#=b,g!#=b%!6E/'QLf!#=b8eQ1dQLeO1!$^]'!t[+!ug\1dQ@gO1SL!1#s8@g!uU/i!uU5L!1#%5Lj!uU-!<s{$!s-$!uU'i!$}T0!uU,!tK%@e!%l7'@eQ!#;%jL^QL_QL`Q!#9IdL!#exl!&|J;S!/N++{!+wH>7PQ6C!%G9Q!$S-'B<!/h;,<C!3p~+k!/fr2!/MT2;!&|k&!4=W3!s_-f<Q!3pWK!%obf!%E?K!$TAbb!vC$s!$TAU!4;1C!&}\E!%Ba9nQ!49_/!8gA&!#f^~!#f^3!#fXU!$Tp%>4!%<5$1f;O2!#f^&hQ1~QAzf<!#X{$f6O2Q1wf=QB^O2QLUQ21fCQ1xf@!%\T'{QA{!%\T/HAQ1xf<!&%Hn!#>`f!/db8LcQ!#>H0d!#>RO!47Y@i!#>T'f\p+!8`:$!#>[Y!#f_~!#f_~!%wj3f!$4j$fJ!%w\9@f!#JO$@f!%w\-!{L$!8:Z$!8gCD3[2A!%wN$[!#R}F!8g<>!u8$ii3\3Hk!#WZ$\!s9$!88l,3\!t_?!7Yb'!8AL3!uk$dp!5_$$!#bx$RQ26Q@;!5_&;!8eP$!5_&+!5Wc+@F!sr&!5]`$Lk!%wu,!s3$O2Q!8gV$Tp+01S!:##$!s'%Q2]Q@JQ@H!8gA4S!8gA%!=$t1p!5eU%!s=2R!to&!s=%f^f2O6fJ!+7m^RO<SLleQLl!|U$O!$yfX1T!$yf$Lm!tl%!5fn$QO!8g>I!s],Q@J!s[%!5;?%I!w{%!s1$Q@I!'X>%<XQ<Y!sQ$!s:%fF!$FF%E!:IR/@H!$Vd%LneQLn!$IP,p!2I}$LoQ1!%z68ip!5^\&!$Pz-p!$Hv-1S!2:m$Lpp+01KQLofkQ!5<#%Crf9Q6zQ!5;l/!2K;/!t1&!1Y0&!$Sn'!sK3!u\$SL!<o|$3ef:!8gX-!-uP$dp!:;%+e!sA2!se&r!$OU1p!$[g$Ls!uv7!8fC'!uv4!$]-0S!$\;$Ltp+01JQLsfkQ!8g[+R!t1&uf9!$\?,!tl%Lu!t;5!v$4!sK3!uA&v!sL'!uC/?O2SLw!uC3o!u;'!u9-x!u93?O2QL!}A$IQLwfkQ!8gX+R!t#&yf9!$Ye,!tl&y!t1,!wB2!sA'!u#&z!t}5EO2SL{!t}3r!t}6|!t}3EO2QL|p+01HQL{fkQ!8gU+R!t#&}f9!$W=,!tb&}!t1,!t}3!sA&!t}&~!t}5KO2SM0!t}/;N!tq+M1!tq3KO2QM1p+01GQM0fkQ!8gB+R!ss&2f9!$U+,!tV%M!2i4&T!sK&3O3SM4eQM4!t]1RO2SM!:4E/;U!t],6!t]3RO2QM6p+01FQM5fkQ!8g2+R!ss&7f9!$SV,!t]&7!t],!sK$8O3SM9eQM9e!#c^2Q!#c^0M!2-3+8QM:O3SM;eSM<QM!2-6}!5Z?$SM=!#cj1!5Xo$!#aW%;!-NG1SM>!#c[41b!#c[5M!<la0!9z?/!sF$@!$S9[1hO!#cI7!3J|&!ty'AQ!7A6S20!%BU'pB!$QL~!$QL~!$QL+!#89+!$@O$!s5'!$Pk'!$?|+r!sI%Lr!sB+!z>k!z2/!5'0$MB!z23!25E91!25E5SMC!zA6!25H5SM!=wH0;!=oF2ME!#XSb;k!ysBB2Q!4SJ,0!#Kn6fv!$L6~!$L6~!%36$!vz$@HO2SMFeQMF!8g'+@H!z?02!8g',@H!z0%!s:$ft!#RG&!#@q&!zw1!&qa,Lq!zh&OO2ep+01AQ!$Ju0!{S-!s5'!yg0!$a4%!{b1z!{b&z!$J:&~!sJ&p+01@!$J-1!si%SMG!#i8'!t3$!'?A3L~!s|&~!sB'f~!$IO7!u%'w!s5,!'=n:Lv!sO%Lv!8g4'}!sG$!#DM/!$6c&Lq!8g4cSfH!$%b2]3!5C%%3]Q5dQ@1O1SMHQ;~Q@!2XGf=5Q=7Q=8Q=!4<&c;[!'=at!,mx-!&cp@!#bL/;!%5t5!,mf?4QJy!7~487\!s>$!,mQJ!2>eE!,mQe!<@`~!<@`O!$^LD!%}}4<!%w\3!':x~!':xK<:Q!,ml-;!,Ao$!,mc%<M!,m]&;!,~S/!&>C'!&cC~!&cCO!':|+!#6-'f!&c1/!s5$!#4m$!s0$_!sI+0!&c>O!#H&%fO1fup!677&Up+01Xp+01Y!&c<~!&c<~!&c<Y!#xO,!:ur@!#uf'M!#=F&!85%$!#u~7!#uq0!sS$!$m{1!:uy+SMIQMHO2SM!6:T0HO1!s>$!#<y$SMKO1SM!6:U8M!6:U-M!6:U5M!6:U5M!6:U,MN!yi$!s-$!#vy%M!6:U1QMJ!#ya:!v]P!6RZ$MI!ub'[QMI!#ON/!u;%OO1SMPQ1dQ!s1%QO!6R9EMO!uf'QQMP!u`'!v:/!0fs$!v`2M!/5G-SM!;DI&1dQM!:mc$!s-$!vW,!3IN,M!3IN%M!3IN+M!8i~01QMO!vW:pB012!=`k$l!$;aF!8zoE3^2A!&-L$^!#ghGn!tFH!8{5i!s+$p!$:QB!s+$s!s+$!8zo>!#ih8!8zo03_3Hwl!v,$_!#i0'!=JH%!|1,!#i4$=!=Pj/!8n,0Z!8n,+!8b9%!8mj$!8lH'!;75'!s<01w!s2&!s@&O!;75&!sL/O3Q61Q!=HR-!<r3+O2SMU!sm&!s<$!8id%SMVQ!1nM0!6Dr+!#85+!8f'%MW!s2+!1nZ$MX!sU&MWQ!8eF/SMY!%db0!v0%!8`m,63!tF&MX!6Du7!tK-!;ms$MZ!s2-[!8G[,!s3$O!8G[o!76`$M\!#S<-!;GR&!#S9/!70j&!#S60]!#S61fw!#S36^!#S3/!=Hw/!sF$!9p-c>K!#H]_!8F{@!$'U'6GO4f9QA;O4f1Q!=D=c!8V`%!175'M`!$%le!%W5$=}!8Xo$Ma!=D|=!=>p~!=>pA!5q%$SMbQ!$#m&!8WP%Mcf8!8W,%!==]xH!$=h&Md!s8-!#?D'!$=hOQ28fWfNfv!8#dT!#Cq$!#Z5~!#Z5z!8D39Q!=X0'MY!#5<3MZQ!;~6'Me!#5#-e!#5#jM\QM]QM^Q!#3S~!#3S'!#M{D!#3Y?6`f3!5i2$:QA[!#3T$!=;EE!#3#gMa!8RF=!=8{~!$4,Q!~z+Mcf9!~q'!=8<~!#J^'1}O2Q!~}1d!#3/jx!#3/R!}I%!#3/~!#3/~!#3/5!=84<3!8P<8SQ!$,w$!'#<jff!'#9$dQ1Q!=g$,Q!=g6&!$$}'!90L$fCf=faQ6rff!8PA,A0!#{x2!#E<$!%`J+`Q!3eq$tO2!;cc$1!8OH-e!%aF7d!sj2^!sj&w!sj%!8P4-!9lp01ZQ6q!s_-]QC]f>Q!=6_tn!#7j$!:ra/fo!#D]6p!#D]6g!#D]2q!#D]6h!#D]0!>ev2Mi!#80b7C!#w_B5Q!=49,B!3/2$!zU$!}@~!}@w!#<HffQMgQMhQ!w>~!w>+!1=q%!#_^1BO1fQO!=1O~!=1O~!#3g&!1C#$!$&Sx!7l@%Mj!}O0q!}O-!=?|/!}C$k!}C3!>q^6Ml!}C0!=2-/!sF$m!$&JX!;j<&!tj$!8K=+SMnQ!8J,N!#IN'!$`8'Mo!s8-!#fy$!2-D$!sL+!8J?NBO1fnfpfsft!#=PR!x{%!#36~!#36~!#36\!z]/MjQMkQMlQ!y=S!xuK!8J?/B!3_f$!u@$!w>~!w>~!w>%!w8/!wJ&!#7N~!#7NI!'#^,Q7mQ!<g<0B!#G^'!}50d!}'H!&eX-!}i,p,2P0fe!}5$rp!8?t~!8?t~!8?tdP!&bQ=D!-3Y%5Y!8?t,Y!8?t+e!$N10!&_S&6!8?Y=1Q12Q!<f,&!s$,SMp!t1,Mp!t1+!8?V4e!&[--!-814!$L>%1!?:l&!2qs$2O!&U6%MU!sX-6!sX8!<eI'SM!8$J0:Q6!4\a0<Q6u!&fa+!8=_,!>0j-O!2_B5M!<T#'>Q6!3+m'Q5;Q!<b8'8EQ:!&[<0!7vP,pB!&gTCEQ5Z!<k|:!<ki'!w;$O3SMr!7|>4f!w-;KQ!v6'!<h\-!81i4@Q!<h0-!vW0OQ!<gC08PQ!<g,,8QQ!<fc@QQ!<fW08VQ!<eE@Q2Tfhfgff!#u[B\fe!#xb&!#jU,!x6'2SMsO1SMtQ1dQ!s1%u!#th1Ms!#uD&uQMt!#tM+!4jY,M!4jY%M!4jY+M!6j}9f!&i_8GQ5Zfh!xJ9!#o3$g!#Q#$!>71$!xL7h!xL=!x57!<f<2x!t34!xwC!<_X'SMw!xz21!$Ts-f!-Bw5!<^h'!/@D%!xv,!}$+!<^<-O!2iD8!<f{1!sk1d!t&'!yl0!}A+1Sf!4$s4!8$q2!wj0HQ5Z!<c]2!&lA&8[!wZ8!<cJ/!&l90!vR'!<bt/f!w/8i!}$8gQ!<b[1iQ!<bO-jQ!<b76!<a|+jQ!<ap:kQ!<ag:Q2Tflfkfj!}'Ei!}'6!-AT'SMxO1SMy!}'$!s1$z!}'3!7SZ&MzQMy!}',{!}'-{!}'&{!}',!2jY<!&yO25Z!,tv2!<[q0!9+<+!|}:k!xI/!83c?!x2$k!|}7!<\~/!sh,t!sh8!8RC+M|!xf0vQ!8QV1!<ZF&l!|j1!82g,!<Yh-!|j=!3xD$!8Vp&!sk'!8Q:0!yM+90Q>Y!yM;!&pY3!u9'!<]m-9!#>,8m!{d794!8M}195Q!<]#,96Q!<\]6!<\J'96Q!<\>997!8LV9Q2Tfpfofn!{bEm!{b6!-@}'SM}O1SM!$-v$}O1SN!4s%2M!7ZS&N0QM~!{b+N1!{b,N1!{b%N1!{b,}!{b<!8/,@!w'$o!z]7o!z]%!8D?1!8-Z4!sh$!8D?'SN2!w_0BQ!8Cw0!<VW'p!z]0!8---!<Uy-!z]=!tm$!u1&!sk,!8C^0!xF,JQ!8CU8!tg-LQ!u1'!<Ys-9!#;D8q!zU8NQ!<YF09OQ!<Y0,9PQ!<Xf6!<XS+PQ!<XG99QQ!<X56Q2Tftfsfr!zSEq!zS6!7j-'SN3O1SN4Q1dQ!s1%5!zS2N!7][&N5QN4!zS,6!zS-6!zS&!0dh'QN3!#A<<!uN%W!v{8r!zM7!u'$!8>64Y!sh8!8>679ZQ!8=k1!<SO&t!zJ1!8%`,!<Rq-!zJ=!vo&s!zJ/^Q!8=R0!x;,bQ!8=I6!xy$!<VU,!8$n4!uP$!<VK79eQ!<V'09fQ!<Um,9gQ!<UK6!<U8+gQ!<U+99hQ!<Tr4Q2Tfxfwfv!z5Eu!z56u!z5,7O1SN8!z5$!s1$9!z537!z5'9QN!7Us+N:!z5-:!z5&!2b%'QN7!z5=!ya$v!ya%!8<d2n!w78w!w78oQ!8<>1!<P[&w!ya1!<PQ,w!uu%w!yaA!sL/!sk'uQ!88>0!we,wQ!8854!xI$!<Q2&9yQ!<Pt99z!3WO3Q2Tf|f{fz!xGEy!xG6!1#a'SN;O1SN<!xG$!s1$=!xG3!<H2&N=QN<!xG,!2qi,N!2qi%N!'$X'QN;!xG=!v[$z!tW%z!v[-6yQ!83e0!uw+:2Q!80%2!$>t%|!y6%!7pp$!$>0'!s<0!t>%!s9$!8/u%!#Dh%!sL/SN?O3Q:4!$>w/!<O4/!sm%!s9$[!s9'!$>qCp!8$S'N@!s5/!$>]$NA!s[&N!:K>&!sC/B!$>z6!#GD0aQ5!9c-$Q59O5SNC!#G^,26Q1=f!#G97!sY,O!55V&!<N\$p+01D!yh;!<Na7C!ys5p!7|&'!un$D!$NC/C!sI5O2SNE!yc-E!yc&!7w^+NFQND!yf9!x{$!7gt+:5!w[&NA!vN/!v70Mr!uv1!$BP:p!9t>&SNG!s51H!%/z,!s3$!3,{4!<N<4!t#1!+L}$NIO2O1SN!<K7/!<N26!v&&SNK!sP0!<N$,E!#4{/!<Ms1E!tF1!#5%+!sr-H!u#A!:Q@&!#6Z/:IQ!<Ol0:KQ!<OS,:LQ!<O'&!y}&!$R,$p+!:s2$!'5R6!yu1G!yu9!0fd'Q5dQ:!&8:%SNL!y\-L!y\&!<Fr,!#40+!tl%O!uhAH!uh8!<L35!+:5&!sM/!<K~,I!w`1!<Kq0!>DR/!w`,!sp-VQ!<M30:WQ!<Lr,:XQ!<LJ$!w#&Np+01Mp+01L!w#HK!w#9K!w#0!&O:%SNM!w#-M!w#&M!w#=!<JH5L!vJ6!<J>,M!vJ1!<J10M!tm+!<K6'!vH0`Q!<Jw,:aQ:_O!7wCH!v55O!v59O!v50b!v5'!$[?,N!$[?%NN!v5=!<I$,P!uf1!<Hv0Q!tF+!%3;'Q6!3%I:!u,$R!u,9!+W/$NO!u0+fO1SNPO2SNQO1SNRO1QN!y{$!uE$S!3$;'!;AB2!3$;9NQ!&Ms&!t?-1SNTO1SNUO2SN!2|{+!;CzP5!<K;3!uP1!$\5'SNWQ:kO2SNXO3SNY!uA&!<RC%f0!wZ$Y!wZ3!uB$!&'_&1_!u?$SN[!t{N!t0'!v$'XO1Q:r!<G0Bf!v,]N!?AR%Q!-Y<1i!v,&!tL$!$%I%S!ufA!wq'!t[_Q:j!t\?f0!t[D:|!#=$%!tF%!9|g$!%5'%!%Db&NOg02T[!$>'_O=!%El4!<H5+!#b?/q!#B5%!s=2Z!tw&!s=%f_!<F~+P!<F~0q!%BU$N!$<v2!#5a0!v/'!%7y&N!;&~0!4VD%N!to$LQN\!9fy$1O6Q;1Q!<FW6q!0+7$N^!tE3!wF+!t;-_!t;2;4O2QN!sP$NQN^fl!0+V&;7Q!<E}0q!%A$$N`!uT7!%@v'!uT4a!t?39O2QNap+01KQN`fl!%B3&;<Q!<EH0q!%@-$N!;'~3o!uN6c!t53?O2QNcp+01JQNbfl!%A/&;BQ!<Dk0q!%?>$Nd!t53r!t56e!t53EO2QNep+01IQNdfl!%@?&;HQ!<D60q!%>5$Nf!t50!sm$V!&nA0Ng!s\&M3QNgp+01HQNffl!%?O&;OQ!<CL0q!%=Y$Nh!t%8!&l7-N!;+}&M8QN!zL$GQNhfl!%>s&;VQ!<BbiMBQMCQMDQ!%4e~!%4e%;bQ!<<f,0!#8t&20!;Ya&!&Yr~!&Yr}!$6xr=QM>QM?Q!%@[R!%@%I;lQ!<8,3!0sh$Nj!s5,p+01aO!<8,~!<8,~!<8,n!wV~!wV%qQ!<,X00!$AG&Nk!s8-1i!|D4Q!<,XO!xC&]p!8%=&bp!32N&d!$X&~!$X&~!$X&P!#Y5$!#62~!#62t!;'g-!%Cq/p+01@O!<&c~!<&c~up+!<&^/f~OTQNUQ!<&['RO1!wq~!wqx|Q!<%;,0!'iG'!uj$!%2E~!%2EzNPQ;~Q:f!wN~!wNw<9Q<=f0QNjQ!#6?0!$PIJ!sT%d!#@%/!s'$a!#6&W!$s7~!$s7{!%86,!#O_$p!#OX%!#Q+>NTQNQO3SNl!#Q#-NVQN[!#Pj0eQ1_QNl!+tF'!s_&O6Q1i!s>&@!s>1!tYJNS!#[2,S!#[2%!#R93!&/5&NQ!&/5'NQ!{L~!{Lv!$q?G!;r/3!;qU,D?!%J[+C!:\F'!%IpE!;pVacQ4RQ!?BQ'!%%mk6Q!;qJ0!&+f4!;kN~!;kNS<LQ1wf1!&&U%!%%~%7f2!'$a$f5O2Q!;ij~!#5t6d!#5~<!#`d'!&%36!#O'2@f[!#6/a!#4a$!#K;~!#K;w!&$l/!#fX,!#zL$!#@b&!&%C8NR!sN%NR!&%CZ!s+$g!&%=h!s+$!%Zz%!#ywGNF!#6Y&SNmeQ!s&-!t?$!&%I4!=Lo'NB!#xW;!&#J$!#xW6NG!#kI%!#x?%n!#x?-n!&%;-!8sg$!;ik$!u9$!+$t%p!8sP&NIO1SNoO2SNpQNI!#bb4G!#bb%F!#bK0d!#bb%!s=2!;ik&!s=%fRf2O6Q!;hz$C!&$bYH!&$b$Nq!s~%!#p5$E!&$bJ!s],QNp!&$b-NoO!&$b&NoQNo!&$b/NpO1!s:%!;hp'<ZQNJO3SNreQNr!%ua,d!#d|%s!#]l-:C!#]b+!%}E0G!#df%tf~QNsf_!#dc&<^Q!;hO0NK!%xk+!;hO3NpO1SNu!#cI$!;hO3?v!&#i,!;hC&!sY%vO!%yN0d!#d\%!%}L/<f!u4,!%}@0G!#dF%xf}QNwf_!#dC&<dQ!;gqA!#}p'e!sK:!to&!5I@%!tq1?O2SN!0n+/<l!tq,{!tq3?O2QN{f|QNzf_!#e#&<jQ!;gN9!$$&%e!sA2!t_&|!t]5EO2SN!'\L/<r!t],~!t]3EO2QN~f{QN}f_!#eO&<pQ!;g'9!t]3!;g$&!t]$O0!t]5KO2SO!+'I/<z!t]+O2!t]3KO2QO2fzQO1f_!#f'&<xQ!;f\0<wO3SO3eQ!t<3RO2SO4!t</=3!t<,5!t<3RO2QO5fyQO4f_!#f>&=1Q!;f'0=0O3SO6eQO6!;ev~!#:-$!%u|1!-W@-!;]F/0!'Q:61U!'Q:A=!'Q:j1!5:j-!%p|-!@jE/!$ssU!4B'%TO!;eF~!;eF~!;eF/E!#?J'!$2j+!%|v2N!-7E%Nv!sB,!%2xkp!&?4&Q2pQ!%to$!ww2R!ww/!yo<S!yoC!@vh1!#Myb=:!#_bN!&ld/frO!;dK~!;dK~!x}$IO2SO7eQO7!%|F+NI!yg0!%|F-NI!yX%!%|F$h!#Kx&!$:Y&!zG1!%|F,Nu!z8&O!;cD2o!zx1!s5'!yL0E!#Ta&!{//!'H3%N!'H3&O!$>i$!;c[-2!sf/!#jt'!t,$!%|=3O0!sI%O!-=u&efr!sD'!%|=0!st&w!s5,!%|=:Ny!sO%Ny!%|='q!sG$!$>+/!%|=&Nu!%|=3!#HAHD!#HA'O8eQ!s&-!#HA8!%||<M!;e29!9QI@N?!$6V1!9QO+!$KO,!9QU+O!9i@'!$H{0!xS%SO!$PW,O!$PW%O!$PW+O!>8<9e!tzH!$MB$O9O1SO;Q1d!s1&<!$Ly1!tq+O<QO!9j5'SO!6IU,O!6IU%O=!tiE!wB$!%h}10!%h}_!s+$n!srH!%hQ~!%hQ;!%gq+p!%gj'!z6=!A8`%!z6,!sg3!;dD$n1!sf$12W!sf%12r11122f>!'6R$!&+n$`2r!t[$3`Q2TfYfXfW!x}=A!$SJ2V!zy&!>$p$!>4/'SO>O1SO?!yI$!s1$@!yI3!96e&O@QO!8~4+OA!yI-A!yI&!+RG'QO!95R1!t],!$X7$!tO$!tr1h!tu0G!tu2B!|j'[QOBO!9X3'2SOCO1SOD!u7$!s1$E!t#/2@!%rp2OC!uF'EQOD!uF'Q!%rp+O!,r/$!~Y0hQOF!tA$SOG!~C+QO!=p'$!s-$!v7,H!v7-H!v7&!=oD+OF!v701QOC!s72!x#;@!v02IO1SOJ!tV$!s1$K!x#3!%vO&OKQO!,|Y'SO!$K&,O!$K&%O!=k>+OI!x#1!tk1!s41!#4Q-!zO=aQ1Bf!+ky$!sT%i3a3HK!',Y$ai3b4Hfr!%tP$!#7y$Z!}i+!#[O9i3c2R!sX%c!}oCi3d4HfoL!t<$d!#9t$!}w-d!%sDBi3e3Hwb!se$!#5F$[i3f2Bo!se$fi3g2Bi!s2$gi3h2B!u9$3hi3i2Bh!s2$ii3j4Hlen!s4$ji3k4Hopd!s4$ki3l5Hdis!':$$li3m3Hop!s3$mi3n3Hg!'8s$ni3o3Hg3!s3$oi3p3H!71#%pi3q3H!71C%qi3r3H!,#U%ri3s3H2!,XD$si3t3H!#f|$3ti3u3H2!st%ui3v2H!ss%vi3w2HM!s2$wi3x2HK!s2$xi3y1F!s1$!89D$1i3z4regs!s:$zi3{5regs!wg$3{o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac binv_close Hf K2 K10 K11 K12 K21 X16 X22 X14 X15 X3 X4 :=
  unfold BINV; cbn [f_in f_out f_hold f_bits f_ob fset_op];
  split; [rewrite (Hf 2%bv eq_refl); exact K2|]; split; [rewrite (Hf 10%bv eq_refl); exact K10|]; split; [rewrite (Hf 11%bv eq_refl); exact K11|];
  split; [rewrite (Hf 12%bv eq_refl); exact K12|]; split; [rewrite (Hf 21%bv eq_refl); exact K21|];
  split; [rewrite (Hf 16%bv eq_refl); exact X16|]; split; [rewrite (Hf 22%bv eq_refl); exact X22|];
  split; [rewrite (Hf 14%bv eq_refl); exact X14|]; split; [rewrite (Hf 15%bv eq_refl); exact X15|];
  split; [rewrite (Hf 3%bv eq_refl); exact X3|]; split; [rewrite (Hf 4%bv eq_refl); exact X4|].

(*                        (            method, IfBk7         ; taken by agreement with                    ;     ;
   proof-only, statements unchanged): dodist's and dodist_ok's distance case in named stages, and their one-step
   unfoldings. The old proof unfolded both by cbn, which zeta-expands the spec's let chain into an exponential goal (its
   7.6 s Qed and 3-5 s set / destruct sentences). The distance case below opens one stage at a time. *)
Definition dk7_pull (x : ffx) (e : Z) (f : ffs) : ffs :=
  if f_bits f <? e then if f_bits (fpull x f) <? e then fpull x (fpull x f) else fpull x f else f.
Definition dk7_fin (e : Z) (f : ffs) : ffs :=
  fdrop (fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask e)))) e.
Definition dk7_copy (x : ffx) (f : ffs) : fstep :=
  if wrap32 (f_out f - x_beg x) <? f_dist f then
    if (x_whave x <? wrap32 (f_dist f - wrap32 (f_out f - x_beg x))) && negb (x_sane x =? 0) then
      FBreak (fset_op f (wrap32 (f_dist f - wrap32 (f_out f - x_beg x)))) BAD (Some MSG_invalid_distance_too_far_back)
    else FCont (copy_tail x (copy_while3 x (wplace x (fset_op f (wrap32 (f_dist f - wrap32 (f_out f - x_beg x)))))))
  else FCont (copy_tail x (copy_do3 x (fset_from f (FOut (f_out f - f_dist f))))).
Definition dko7_pull (IN0 e : Z) (f : ffs) : bool :=
  if f_bits f <? e then (f_in f + 1 <=? IN0) && (if f_bits f + 8 <? e then f_in f + 2 <=? IN0 else true) else true.
Definition dko7_copy (x : ffx) (ON0 WN0 : Z) (f : ffs) : bool :=
  (1 <=? f_dist f) && (3 <=? f_len f) && (f_out f + f_len f <=? ON0) &&
  (if wrap32 (f_out f - x_beg x) <? f_dist f then
     if (x_whave x <? wrap32 (f_dist f - wrap32 (f_out f - x_beg x))) && negb (x_sane x =? 0) then true
     else window_ok x ON0 WN0 (fset_op f (wrap32 (f_dist f - wrap32 (f_out f - x_beg x))))
   else true).

(* the two unfoldings are checked by conversion; the record updates and copy loops stay folded while it compares the
   two sides (IfBk7 round j11: 306 s + 236 s without this, 0.2 s with it) *)
Local Strategy opaque [fdrop fset_dist fset_op fset_from fset_len fpull cp1 copy_op copy_while3 copy_tail copy_do3 wplace window_ok].
Lemma dodist_S_s05 : forall k x s0 here f,
  dodist (Datatypes.S k) x s0 here f =
  if negb (Z.land (code_op here) 16 =? 0) then
    dk7_copy x (dk7_fin (Z.land (code_op here) 15)
                  (dk7_pull x (Z.land (code_op here) 15) (fset_dist (fdrop f (code_bits here)) (code_val here))))
  else if Z.land (code_op here) 64 =? 0 then
    dodist k x s0 (code_at s0 (is_distcode s0) (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here))))
      (fdrop f (code_bits here))
  else FBreak (fdrop f (code_bits here)) BAD (Some MSG_invalid_distance_code).
Proof. intros. reflexivity. Qed.

Lemma dodist_ok_S7_s05 : forall x s0 IN0 ON0 WN0 k here f,
  dodist_ok x s0 IN0 ON0 WN0 (Datatypes.S k) here f =
  (code_bits here <=? f_bits f) &&
  (if negb (Z.land (code_op here) 16 =? 0) then
     dko7_pull IN0 (Z.land (code_op here) 15) (fset_dist (fdrop f (code_bits here)) (code_val here)) &&
     ((Z.land (code_op here) 15 <=? f_bits (dk7_pull x (Z.land (code_op here) 15) (fset_dist (fdrop f (code_bits here)) (code_val here)))) &&
      dko7_copy x ON0 WN0 (dk7_fin (Z.land (code_op here) 15)
                             (dk7_pull x (Z.land (code_op here) 15) (fset_dist (fdrop f (code_bits here)) (code_val here)))))
   else if Z.land (code_op here) 64 =? 0 then
     (code_op here <? 16) &&
     ((code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)) <? ctab_len (is_distcode s0)) &&
      dodist_ok x s0 IN0 ON0 WN0 k
        (code_at s0 (is_distcode s0) (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here))))
        (fdrop f (code_bits here)))
   else true).
Proof. intros. reflexivity. Qed.
Local Strategy transparent [fdrop fset_dist fset_op fset_from fset_len fpull cp1 copy_op copy_while3 copy_tail copy_do3 wplace window_ok].

Lemma dodist_sim : forall k regs0 regs m f didx,
  let here := code_at s (is_distcode s) didx in
  let cb := code_bits here in
  KR regs -> MEMI (SAVED6 S P0 WB regs0 X) m (f_ob f) ->
  getr regs 13 = zw (DC + 4 * didx) -> getr regs 5 = zw (code_op here) ->
  getr regs 14 = zw (f_hold f / 2 ^ cb) -> getr regs 15 = zw (f_bits f - cb) ->
  getr regs 16 = zw (I0 + f_in f) -> getr regs 22 = zw (P0 + f_out f) -> getr regs 27 = zw (f_len f) ->
  getr regs 3 = getr regs0 3 -> getr regs 4 = getr regs0 4 ->
  0 <= didx < DCN -> cb <= f_bits f -> FB f -> 0 <= f_len f < 2 ^ 17 ->
  dodist_ok X s IN ON WN k here f = true ->
  SIMRES regs0 regs m (dd_pc (code_op here)) (dodist k X s here f).
Proof.
  induction k as [|k IH]; intros regs0 regs m f didx here cb HK HM H13 H5 H14 H15 H16 H22 H27 Hg3 Hg4 Hdidx Hcb HFB Hlen Hok.
  { cbn [dodist_ok] in Hok. discriminate Hok. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr. pose proof (code_val_range here) as Hval.
  assert (Hh1 : 0 <= f_hold f / 2 ^ cb < 2 ^ (f_bits f - cb)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  rewrite dodist_ok_S7_s05 in Hok. fold here cb in Hok.   (*              was cbn [dodist_ok] *)
  apply andb_prop in Hok as [_ Hok].
  rewrite dodist_S_s05. fold here cb.   (*              was cbn [dodist] *)
  rewrite (fdrop_eq f cb) in Hok |- *. rewrite (Z.shiftr_div_pow2 (f_hold f) cb), (wrap32_id (f_bits f - cb)) in Hok |- * by lia.
  unfold dd_pc.
  destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [Ho16|Ho16]; cbn [negb] in Hok |- *.
  - (* [comment removed for export] *)
    destruct (blk_DD1 m (code_op here) regs HK H5 ltac:(lia)) as (R1 & Hms1 & HK1 & Hfr1). unfold dd1_pc in Hms1.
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
      { destruct k as [|k'']; [cbn [dodist_ok] in Hok; discriminate Hok | rewrite dodist_ok_S7_s05 in Hok].                    
        apply andb_prop in Hok as [Hc _]. apply Z.leb_le in Hc. exact Hc. }
      destruct (blk_DL2 C (SAVED6 S P0 WB regs0 X) m (f_ob f) didx hold1 bits1 R1 HK1 HM Hdidx
                  ltac:(rewrite (Hfr1 13%bv eq_refl); exact H13) ltac:(rewrite (Hfr1 5%bv eq_refl); exact H5)
                  ltac:(rewrite (Hfr1 14%bv eq_refl); exact H14) ltac:(rewrite (Hfr1 15%bv eq_refl); exact H15)
                  ltac:(lia) ltac:(exact Hh1) Hop16 ltac:(exact Hi) ltac:(exact Hcb'))
        as (R2 & Hms2 & HK2 & B13 & B5 & B14 & B15 & Hfr2 & Bh2 & Bb2).
      eapply SIMRES_steps; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (IH regs0 R2 m f1 didx'); cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob].
      all: try assumption.
      * chase.
      * chase.
      * chase.
      * chase.
      * chase.
      * lia.
      * unfold FB. subst f1. cbn [f_hold f_bits f_in f_out]. lia.
    + (* [comment removed for export] *)
      destruct (blk_BADD C (SAVED6 S P0 WB regs0 X) m (f_ob f) R1 HK1 HM) as (R2 & Hms2 & Hfr2).
      cbn [SIMRES]. exists R2. eexists. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      pose proof HK1 as HKc. destruct HKc as (K2 & K10 & K11 & K12 & K21 & _).
      assert (X16 : getr R1 16 = zw (I0 + f_in f)) by (rewrite (Hfr1 16%bv eq_refl); exact H16).
      assert (X22 : getr R1 22 = zw (P0 + f_out f)) by (rewrite (Hfr1 22%bv eq_refl); exact H22).
      assert (X14 : getr R1 14 = zw (f_hold f / 2 ^ cb)) by (rewrite (Hfr1 14%bv eq_refl); exact H14).
      assert (X15 : getr R1 15 = zw (f_bits f - cb)) by (rewrite (Hfr1 15%bv eq_refl); exact H15).
      assert (X3 : getr R1 3 = getr regs0 3) by (rewrite (Hfr1 3%bv eq_refl); exact Hg3).
      assert (X4 : getr R1 4 = getr regs0 4) by (rewrite (Hfr1 4%bv eq_refl); exact Hg4).
      binv_close Hfr2 K2 K10 K11 K12 K21 X16 X22 X14 X15 X3 X4.
      split; [unfold FB; cbn [f_hold f_bits f_in f_out]; lia|].
      exists m. split; [exact HM|]. reflexivity.
  - (* [comment removed for export] *)
    set (hold1 := f_hold f / 2 ^ cb) in *. set (bits1 := f_bits f - cb) in *.
    unfold dko7_pull in Hok. unfold dk7_pull in Hok |- *.   (*              the pull stage opened *)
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
    rewrite Epull in Hok |- *. clear Epull.
    destruct (dpull (ic_input c) (f_in f) hold1 bits1 e) as [[fin' hold'] bits'] eqn:Hdp.
    cbn [f_bits f_in f_hold f_out f_len f_dist f_op f_from f_ob] in Hok |- *.
    pose proof (dpull_cases _ _ _ _ _ _ _ _ Hdp) as Hdc.
    assert (Bb' : 0 <= bits' < 64) by lia. assert (Bi' : ic_next_in c <= fin' <= IN) by lia.
    apply andb_prop in Hok as [Heb Hok]. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Heb. apply Z.leb_le in Heb.
    unfold dko7_copy in Hok. unfold dk7_copy. unfold dk7_fin in Hok |- *.   (*              the last two stages opened *)
    unfold fset_dist in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
    rewrite (fdrop_eq _ e) in Hok |- *. cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob] in Hok |- *.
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
    pose proof (blk_DX C (SAVED6 S P0 WB regs0 X) m (f_ob f) didx hold1 bits1 (f_in f) regs HK HM Hdidx H13 H5 H14 H15 H16 ltac:(lia) Hh1 ltac:(lia)
                ltac:(intros Hc; apply Hin1; rewrite He; exact Hc) ltac:(intros Hc; apply Hin2; rewrite He; exact Hc)) as HDX.
    change (code_op (code_at s (is_distcode s) didx) mod 2 ^ 4) with (code_op here mod 2 ^ 4) in HDX.
    rewrite <- He, Hdp in HDX.
    destruct HDX as (R1 & Hms1 & HK1 & A13 & A15 & A14 & A23 & A16 & Hfr1 & _ & _ & _).
    change (code_at s (is_distcode s) didx) with here in A23.
    destruct (blk_DOP C (SAVED6 S P0 WB regs0 X) m (f_ob f) e bits' hold' (code_val here) (f_out f) R1 HK1 HM (slot32_in regs0)
                A13 A15 A14 A23 ltac:(rewrite (Hfr1 22%bv eq_refl); exact H22)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & HK2 & B15 & B14 & B23 & B6 & Hfr2 & _ & Hd17 & _).
    replace (hold' mod 2 ^ e + code_val here) with dist in Hms2, B23, Hd17 by lia.
    fold opd in Hms2.
    set (f5 := mkF fin' (f_out f) (hold' / 2 ^ e) (bits' - e) (f_len f) dist (f_op f) (f_from f) (f_ob f)) in *.
    assert (B16 : getr R2 16 = zw (I0 + fin')) by (rewrite (Hfr2 16%bv eq_refl); exact A16).
    assert (B22 : getr R2 22 = zw (P0 + f_out f)) by (rewrite (Hfr2 22%bv eq_refl), (Hfr1 22%bv eq_refl); exact H22).
    assert (B27 : getr R2 27 = zw (f_len f)) by (rewrite (Hfr2 27%bv eq_refl), (Hfr1 27%bv eq_refl); exact H27).
    assert (Bg3 : getr R2 3 = getr regs0 3) by (rewrite (Hfr2 3%bv eq_refl), (Hfr1 3%bv eq_refl); exact Hg3).
    assert (Bg4 : getr R2 4 = getr regs0 4) by (rewrite (Hfr2 4%bv eq_refl), (Hfr1 4%bv eq_refl); exact Hg4).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hpre2. clear Hms1 Hms2.
    destruct (Z.ltb_spec opd dist) as [Hwnd|Hdir].
    2:{ (* [comment removed for export] *)
      replace (dist <=? opd) with true in Hpre2 by (symmetry; apply Z.leb_le; lia).
      destruct (blk_DCh C m dist (f_out f) R2 HK2 B22 B23 ltac:(lia) ltac:(lia) ltac:(clear - Hdir Hxbeg0 Bo; subst opd; lia)) as (R3 & Hms3 & HK3 & C5 & C29 & Hfr3).
      destruct (do3 C (SAVED6 S P0 WB regs0 X) m f5 R3 HK3 HM ltac:(subst f5; nf; rewrite (Hfr3 22%bv eq_refl); exact B22) ltac:(subst f5; nf; exact C29)
                  ltac:(exact C5) ltac:(subst f5; nf; rewrite (Hfr3 27%bv eq_refl); exact B27)
                  ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia) ltac:(subst f5; nf; lia))
        as (R4 & m4 & Hms4 & HK4 & HM4 & D22 & Hfr4 & E1 & E2 & E3 & E4 & E5).
      subst f5. cbn [f_in f_hold f_bits f_out f_len f_dist] in E1, E2, E3, E4, E5.
      cbn [SIMRES]. exists R4, m4. split; [eapply msteps_trans; [exact Hpre2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      unfold CINV. split; [exact HK4|]. split; [exact HM4|].
      split; [rewrite (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl); exact Bg3|]. split; [rewrite (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl); exact Bg4|].
      split; [rewrite (Hfr4 16%bv eq_refl), (Hfr3 16%bv eq_refl), B16, E1; reflexivity|]. split; [exact D22|].
      split; [rewrite (Hfr4 14%bv eq_refl), (Hfr3 14%bv eq_refl), B14, E2; reflexivity|].
      split; [rewrite (Hfr4 15%bv eq_refl), (Hfr3 15%bv eq_refl), B15, E3; reflexivity|].
      unfold FB. rewrite E1, E2, E3, E4. lia. }
    (* [comment removed for export] *)
    replace (dist <=? opd) with false in Hpre2 by (symmetry; apply Z.leb_gt; lia).
    rewrite (wrap32_id (dist - opd)) in Hok |- * by lia.
    set (opw := dist - opd) in *.
    destruct (blk_DW C (SAVED6 S P0 WB regs0 X) m (f_ob f) dist (f_out f) R2 HK2 HM (slot24_in regs0) (slot16_in regs0) B23 B22 B6
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HK3 & C5 & Hfr3 & Hopw & Herr).
    fold opd in Hms3, C5, Hopw, Herr. fold opw in Hms3, C5, Hopw, Herr.
    destruct ((x_whave X <? opw) && negb (x_sane X =? 0)) eqn:Eerr.
    { (* [comment removed for export] *)
      destruct (blk_FAR C (SAVED6 S P0 WB regs0 X) m (f_ob f) R3 HK3 HM) as (R4 & Hms4 & Hfr4).
      subst f5. cbn [SIMRES]. exists R4. eexists. split; [eapply msteps_trans; [exact Hpre2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      pose proof HK3 as HKc. destruct HKc as (K2 & K10 & K11 & K12 & K21 & _).
      assert (X16 : getr R3 16 = zw (I0 + fin')) by (rewrite (Hfr3 16%bv eq_refl); exact B16).
      assert (X22 : getr R3 22 = zw (P0 + f_out f)) by (rewrite (Hfr3 22%bv eq_refl); exact B22).
      assert (X14 : getr R3 14 = zw (hold' / 2 ^ e)) by (rewrite (Hfr3 14%bv eq_refl); exact B14).
      assert (X15 : getr R3 15 = zw (bits' - e)) by (rewrite (Hfr3 15%bv eq_refl); exact B15).
      assert (X3 : getr R3 3 = getr regs0 3) by (rewrite (Hfr3 3%bv eq_refl); exact Bg3).
      assert (X4 : getr R3 4 = getr regs0 4) by (rewrite (Hfr3 4%bv eq_refl); exact Bg4).
      binv_close Hfr4 K2 K10 K11 K12 K21 X16 X22 X14 X15 X3 X4.
      split; [unfold FB, fset_op; cbn [f_hold f_bits f_in f_out]; lia|].
      exists m. split; [exact HM|]. reflexivity. }
    (* [comment removed for export] *)
    eapply SIMRES_steps; [eapply msteps_trans; [exact Hpre2 | exact Hms3]|].
    match goal with |- SIMRES _ _ _ _ ?res => change res with (FCont (copy_tail X (copy_while3 X (wplace X (fset_op f5 opw))))) end.
    apply (win_sim regs0 R3 m (fset_op f5 opw)); subst f5; cbn [f_hold f_in f_out f_bits f_len f_dist f_op f_from f_ob fset_op].
    all: first [ assumption | exact C5 | chase; assumption | subst opw opd; lia | lia ].
Qed.
End Walk.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
