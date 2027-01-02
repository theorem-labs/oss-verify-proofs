(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_2. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_3. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_4. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_5. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_7 () := KReplay.lz_vm "#$H_C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!s|V4D17b3J6U5If6_16KREGS6C9!spU3J6S:InffastCtx6ffx_ofC!u`f<!u`&State:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addr!wa`3IS6:is6_LENFIX!srd;is6_DIST!ssZ!wfGcode!wf|!t'$!wfYU!za/MEMINV!vn]D6U6Segs6u8s6u_seg!zRh6ZIface7arr_lenI!#5U<Z!~SY!w'@9ic_outbuf!#3VfSAVED6C!#5Fq4f_ob!#6e15Logic2eq00C8!t=VPropExec4getrK!#84C!#9I=1Z!#9B-!tk-4True01C!t'@4BvWf!{DW2E1:SymEx2Expr2zw!w<wp!s{s6f!~1$!s}s5f_lenC56Stdlib6ZArith6BinInt1Z3add!tAvout!w;vin!w;vhold!s}vbits!w<<2le!sB>t!wt=pow!sC=sub!x9tx_beg!#3g73and00!~[@1!#<Cuc_next!xyj!t&08ic_input!#F5;4bool00!#AHZ;!#<`%Safe9window_ok!#:Vus_!t+%K!u?A1!#=:rgetC!tA;9andb_prop!{#=leb!sC=eq!{Dt7x_wnex!u'=4and!tDxsiz!~`=3ltbC<!tCU!#?Y073FXG4Walk6SIMRESK!#85sstep!y\i!s~/9copy_tail!t$s;!t$$while3!w#pwplac!x?=6leb_l!#I}W!tA147blk_DWP!t9<>pow_pos_nonn!#7`9!#B\$0!sj<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!uz<modulo!#5Ds7is_bitsK!#G':1!#7u;:comparison!v+>7!sL%e!#6K<list02I!vI5:ZM!s1';!s|%!uh$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!#JWA3!vBN1!wbB!xq=!sF%!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!{bF3Op203K!uOA!y5=!#bf&2!uQF5!t~E!v@G3!uJI!v<F3!sIE4!t;I!uQF7!yr<8B!uQ&!sH6!}g-CZ!sT$Checker_sound!sXA=!sX0!sR6!|W&4f!{B5!#8M&x00I!#XRU6CatSim6msteps!#Y>bmk!#U,X!#_B27s6u_rom!#?-e6dwp_pc!spe1<!#jG$_fram!#@pe1;kregs6_kept!#[CY9!#[C$Tac6reg_in!#LvA2!#>:;8eqb_spec!#P{us!#KB$!#7;;7reflect!#c`u!tK$size!#I1sfset_from!#K3r7fromptr!#K5t7copy!#`^u8!v&$len!#Slm6wrap32!v{|2!v{t!u{$op!#N+oWB_po!#_C<8lt!}k%!|i<8BoolSpec!#xyf!#NR$W1h!uZo8slot8_in!s{o9slot40_inC!#;t68eq_ind_r!#]vZ<!#]v%Model3cp!#hD<6to_na!#cn<6of!sF$!usn@legB_join_simres!xhe5;w!s{$22a2cC!#?M\<!#?M$_tran!{=44Znat5Z2Nat2id!#3Rm9!#3R$_!s{Y!v$28cpn!#n}$!yRg7cpn_ou!ssi!#[;$op_cp!|\p<stubA!yc&I!#78z0!#78r6f_from!~`83not!#5gk2!#5gt0_in!#MyE7!#J'75False!#8@f55wlegA!#KX5;ZifyClasses;rew_iff_rev!t_3Peano2l!#_k>3max!t0B5mkrelI!#ZM?0!#3V8Nat2Z6inj_le!t4Eapp!sK68ZifyInst@!#7T$_!#7{$_eq!#=1<max!#=16!#Nm%or!#XaG6!#:]8!w2%fl!uFB6!uF$2!sLB3inj!uj?7Inj_Z_Z!tY86!#<8$!|Ymm!zsk2C3!$&Q$7tactics<f_equal_help!u#me!#@Fow3!#=Jl7cpn_len!$=0e5f!$:0c!tb%6cpn!#zpY!#<v6!$$`Z!sr7!$>]Z!sr+6!sr$I7srcn!#{4Y!tf23w3B!zhl3h!#D6o98".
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
  ltac2:(KReplay.run1z (kr_t_If6_7 ()) [] "#A_+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LQ!sv&8O1O1O1pB1000S1?g003nS1@g005DS1Ap,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg006Np,1sp,1cp,1rO3S1Bg007XS1Cp,1sO1g0094S1D!s4+:QS1Eg00;_S1Fg00<kS1Gp,1Sg00>8!sM%O4S1HQ1EQ1FQ!sC+?T!sC,If2O<S1Jg00A1S1Kg00B;S1Lp,3mem!u'$g00CHS1Mg00D[S1Ng00E9p,1cO1O2S1O!uK/P0g00FTS1!s7,!uW$f4Q1BO5f2g00G^S1Qf1O1O:g00I3S1R!vk%IMS1Sf4g00JOS1TQ!wx$K2S1UQ!x0%Vg00KPS1Wg00KlS1XQ15Q1VO2dO3S1YO2g00LOS1Zg00MTS1[f2!w\$3Q!t1$Q1Sf5Q!t#$Q1UQ11!s%$!t$$\O1S1]O1S1^Q1WQ!t$&^!t$$O2Q!sx$NiS1_f3!sx36!sx42!s+$!ye&`O1S1a!s2%b!t&-b!u+&c!t,'P@S1df4!t,37!t,-2Q!tw%eO1S1f!ss-f!ss&g!ss'QVS1h!wV'R3S1if5O1O2!t&18!t&-!{S$j!sz-j!us,Q!sr$I0g00SIS1kf6!sr59!tv11!uz/lO1S1mO1S1n!t/-n!v|0T^S1of7!uu3:!v|1!sp$pO1S1q!sp-q!sp0V5S1rf8!sp3;!sp1!ti&s!sm-s!vd&tO2Q1Sf<Q1tO2!si/<!si-7O1S1u!sd-u!sd&v!sd%=Q1vO2O3g00WLS1w!s[$3O1Q1[f;O1!zj$WhS1xQ1_f<!~/$XDS1y!v_'!tn&z!t~'8O1S1{O1S1|O2S1}O2!tf$NQ1_f=O1Q1hQ1[f=!so%aS1~Q1i!s5&Y>Q1BO1S20O2!ta&ZTS21Q1wQ1sQ1df>O1O2Q1x!s2&Q1}O2O2Q!sI$g00ZoS22Q1of?!sN+!s2$Q1yQ1zQ1r!s?%!sZ,Q22Q1rf@!sU+!s2$!uA$;O1S23!t,0[MS24!#3W$Q1kfA!s\%w!s2&Q1MQ1Ng00\i!#3{'25!sg$1wQ20Q1ifB!sY%Rg00^CS26g00^cQ1BQ1O!se+`1S27!#5O%2S28fCO4g00aLS29O3p,6Hwin_bQ1N!u:+f0O2S2:Q1xf0Q28!uV0g00al!sS$!s{&f1O3S2;!ug%2;!x6'2!ui$!s$$2O2!#8m$i201ipB1120g00c?S2<g00cbS2=!x6$ifEO1Q1dfE!uN%OO2S2>Q26Q!uQ$d?S2?g00d\!xF&@Q22O2S2Ag00f4S2BQ2=Q1[fE!xm$fR!sM&CO2!sj+gjS2D!sJ&!t8+S2EQ!tQ&~Q2C!sE&O2S2F!s2+!u~$!sL&2F!ts,28O2n010!s#$20000!t<'Q2DQ2@!sg-!tm-!sl$CQ2@O2S2G!sX/1~!sI'!sC%H!t9-B!tt-G!tt-IQ2H!tp+!tI/~!sc&!sF$S2J!u8%2@!sQ$S2K!s4$J!u::!ua%I!ua<1!ua/!v_/!uj,S2L!v_9L!v_?!t21!s401S2Mf1O3!zM$R!tH$>Q29!#4[$26Q2M!s4$O2!sG-!yr'F!x`%F!yr+!s_0!s%%A!wl,FO1Q!yQ,!wa$[!sj0S2N!yL3!s>&O!s2+!uk0O!tM,!yLGF!yL1!t^$!yA6F!yA+P!t--!yA4!ti&QQ2PO!yA<!sr$PO2S2RO2Q!y6&R!y6@Q!uK<!y60N!y63!t^&S!vI9S!vI?!y6?!xB$g00hGS2TfJfIfHQ1TQ1<!#4F,!s%5!#@N-!s%+7O1S2UO1S2VO1S2WO1S2X!#5%$S2YO1S2Z!s4'[!#5@%!s3$\Q1WO3S2]g00iZS2^g00k2S2_Q1Bg00lLS2`!s1%mhS2aQ1BfG!#9;$O1O5f0!zv3H!z2%H!zvJI!zv7I!sj%I!w;%b!zv3!s>&c!s2+!wS0c!sa+!zvHI!zv1I!zv:I!zv+d!t--!zv4!ti&eQ2dO!zv<!sr$dO2S2fO!zv+f!zv@e!uK<!zv0b!zv3!t^&g!vI9g!vI?!zvDQ1N!#<u&!xq&f1f!t[$!sC$wf2f1!#<:&S2hQ1w!sF%S2i!sX,!sJ$!sX$S2j!sR%Q2jQ1wf3f!#<x'g00o;!sc%f1n20!tZ'1!tw$000i211mpB0121i221n!s1$2S2k!tr'hpB1121!s+$2S2lf0!zm&K!z%%K!vF%mQ1Of2!u4$Q!s3$O2g00o[p,2fx!#N',p,2ra!#Op-!#PA:p,1CfMQ1[fLO1fNfKfIg010fS2n!#Br%L!|7%xQ22Q1zO2S2o!#By+M!sC/!#CL&NO!#@3,!vQ&!sX&!sf$pg011NS2qg011jS2r!s^&O!#A4$pB!vP%32Ha!vF$3Q2pQ2q!sj'y!sU,!t50123g012NS2sp,1SQ1U!#Fm$2tO2S2u!se%p,1S!#Cy%2Q!s@%v!#Bh&13?S2w!sb$2t!u83S2xQ!v2&!#N`'pO1S2yO1S2zO1S2{O2S2|Q!v>+2{!v:2!sH%}!z2,~!s/&30!uY&!v&%2{!u~,!ux%S31!u{0!sk,!uo%S32!tl-:O1S33O2S34!t\,33!t\2!sH%5!t\+36!s/'7!t\033!t\58!t\0!sk,!t\'9!t\'|O2S3:!tT,1|!tT,!v#,3;!s/'<!tI01|!tI5=!x|1!v#4>!tI&2!uU$?!wU-!uw3!sH%@!tT,A!s/'B!wU1!uw6C!uw1@!tT3D!wU,!y8$3EO2S3F!wU-E!wU3!sH$G!t\,H!s/'I!wU1E!t\5J!t\1G!t\3K!t\'D!#L$'3L!w[-!s=+!~%1!sT-M!tf,N!s/'O!wr1D!#L/+!tl1P!tl1M!tl3Q!tl'C!t>,R!tl-C!tl9!sT-S!tl,T!s/'U!tl1C!tl;V!tl1S!tl3WQ2sp,2ZP!#35$3X!sP%!s9$O2Q!#3E&Q2w!sL,!#3A13Y!uX%g013_S3Z!u/,[!y#-Z!u]8!sT/\!u],]!s/'^!y31Z!u];_!u]1\!u]3`f1g0158S3ag015Rg0168Q!#7Z%O2Q2oeS3bO1S3cQ3]f5Q!s3%dQ3Tf8!s3&eQ3Nf;!s3&fQ3Hf>!s3&gQ3AfA!s3&hQ3;fD!s3&iQ36fG!s3&jQ2~fK!s3&k!xn'rfh!#9]6i!#8N/-0!#<9%!s%:g016YS3lg0179S3mg017eS3ng018QS3o!sI%9:S3p!s1&cS3qQ!s%=g01:BS3rO1O1S3sO1S3tO1S3u!s7%vO1S3wO1S3xO1S3!~b$zO2S3{Q!t;':aS3|!s1%;J!s-&k!#ZQ$2S3}Q!tX$Q3xO2S3~O3S40!sa%!s?'wO2S41!s4'rO2S42O3S43O3S44O3g01<IS45O2S46g01=5S47Q3mO1!sB$=US48!s5$g01>5S49Q1NQ!s+$g01>SS4:Q1Nf3O2S4;f:Q!sF-Q!sA%4O2S4<f:g01?1S4=Q1NO1O4S4>!sU88O2S4?f5Q!sP+f:!s2,O4O4f1!s]1!sB%!ss,!s6,!sw$7O2S4@!s_$2!s_A!sU$:O2S4A!tB/S4BO4S4C!t}89O2S4Df6!sU/E!u$3O4S4Fg01?OS4G!s>$g01?mS4Hg01@QS4I!s;'A<S4Jg01A[S4KQ4Kg01B;S4Lg01B[S4MQ!sQ&Q4JQ!sG$Q!sB$C?S4!z~&CjS4OQ1NQ11Q1mO1S4PO2S4Qg01DMS4RQ!sD%2WO2S4SO4g01E4S4TO7S4Ug01ETS4VQ4KO1Q4H!t=:F6S4W!sB7Q!tp9Q!tk'FZS4X!tM$2O2S4YQ!t^+!#Ou+4O1S4ZO1S4[!}r$4Q!tk%\g01G=S4]!t07f<O6S4^O7S4_Q!u6A!tr@!t\'2Q2V!|p$4`g01GaS4ag01HHS4b!sL-!{\$cg01HkS4d!s?$SQ4QO3S4eO3!u0+f!t`a`g01INS4gg01J5S4h!s<$!ve$1zO2S4iQ10Q1{O1O3S4j!tE+k!tEa!t/%U!#3q&4l!ws$c!t,+m!t,a!xj/]O2S4n!t$+o!t$meO2S4p!t$+q!t$m2Q2UO1S4rO2S4s!t0+t!t0dg!t0'7O2S4u!t$+v!t$m1!xC+w!t,+x!t,,W!t,\!y4,y!sVBc!sV$!zk,zO7O8!s$5g01JX!sn,LO2S4{g01K:f0f2Q3aQ26Q29O2!#T:$g01Klf0f2!#T<%dg01L!#3w%f1O3O4S4|i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#C%$@i2A4__p!t[%A!#@^CQ1wf6!#<A$}!#n$+:O2S4~f;O2S50!#r8$f9Q1hf2Q1~f:!sV$51O2O3S52Q1xf:Q1}O2S53Q!#sb+f4O2S54Q4~!s%&1x!t&'55Q55Q21Q55Q53!#Fe0!s+V127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0!#rt%jO1!#OE%!s2%1i!s,%_!s@%0!#Kc'!#I~'!#GP'!#Xb%ZPQ1[fjO1fWfYf\f]f^p,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0OEi2B7__arith!yv$Bi2C7__sat84!s7$Ci2D!s7&1!s7$Di2E!s7%79!s7$Ei2F!s7&7!s7$Fi2G!s7&5!s7$Gi2H!s7&3!s7$Hi2I!s7&!s{%Ii2J!s7%6!s{%Ji2K!s7&6!s7$Ki2L!s7&!s{%L!s='M!s=&!tK%Mi2N!s7&8!s7$N!sv'O!t@&0!s7$O!tF'P!s=&2!s7$P!tn'Q!s=&!u|%Q!u>'R!s=&!tc%R!s+$Fi2S!s=&!tA%S!s+$Ei2T!vX&!tA%T!s+$Di2U!s=&!tA%Ui2V!s7&!v<%V!s+$COCg01M7S56Q!$0E$21g01MQS57Q1Lg01NUS58p,2fxfO!#iX%2\!#},&<Q2\O2dO3Q1=efNg01OWS59O5Q!sZ'0g01PcS5:!#c]%MO1O2fNQ59O5O3Q16Q15O1S5;!#~D+!#bI$5<Q1SfPf0O2O3i2W1r!{A$WO2i2X1R!~k$XO2Q!u/-Q!u&$!tI+PQ2]fOQ!t]1Q!tX+N!tX$O!tX'!tP+!tG%Q!tG%!tB'!t=%Q2TfQfPfOQ2]Q2^Q2_Q1BQ2`!s+$aQ1BfN!#k#0!td6RQ2]fQ!td<P!td$Q!td:S!td1!t+5SQ2]fR!t+11!t+,Q!t+$R!t+41Sf2f0O2Q1SfT!t2/Q2TfUfT!s~$!uh9R!uh0!t\1UQ2]fT!t\13!t\,S!t\$T!t\75!t\'W!t\/g01Qm!$7O?Q1B!#4x+!#52+HQ1IfWf5Q47Q5;O1S5=!#<6$g01S=Q5=!tX';!#<B'TLS5>f0Q5=O2g01UTS5?O3f2f1O1!#e_&Y1k!y/$YOAQ!$98A!tg?5O<S5@g01V4g01VVS5A!sF&22!tK$X0S5B!#:S$Q!sB/3S5CQ2?!s:02S5DO2Q5DQ26Q5BQ5C!#qx-f1!#p?+ZO1g01XSS5E!#YW'!#r&-Z!#k#$ZO1O2S5F!#n_+!sV'!sK&O2S5G!s2+!#ne-5G!sg+!#p27S5H!t@,!u;+!sp,!tx-!su$!tF'!sQ'O2S5IO!#rP3Z!sI2J!tT-!#rV,5I!u7-KQ5JO!#rV2!ta,~!si&!sL$S5L!uY%!w>,8O2S5M!s:$L!#rm>5K!v0<!#rm-!w40!v63S5N!w49N!w4?!t81S5O!sE0!#rv%!}u1]Q2]f\!}U$S5P!s=+;Q26Q1=f2!#{731!#{43!s/'2XO1S5QO1S5RO1O1S5S!#zi+!#zo%5T!#zo$5U!t/%!y'3[!uP$!#|S51Q!#{_/5V!sn&W!to:!#|h&5SO1S5X!tU3Y!se&Z!v_1S5[!vQ1!v9&O3Q2Tf_f^!vN$!#5{36Q1@f3!s-%!|g%g01YmS5\f\g01[GS5]!|c3\!xU%^!s,%_O1S5`Q1dQ!s1%aO2Q5\g01\aS5bQ1Bg01^9S5cQ5_g01_RS5d!sx$aQ5`O2O1O!~t$eg01`dS5f!{4$iQ5eO1Q1_!s-$!sL%Q5_!y<1!u+,!wN/!tl&g!uJ2b>S5hQ5\f\Q!uH&I!sT+!sX%iQ!tg%1[Q5i!}Z0!sF%jO1S5k!u_$!s1$l!{v%!tP3dQ5\Q!uo$Q5cQ5j!s|&5lQ5k!ue'Q5]Q2!s}&m!uR%!sZ/hQ5m!#3%/n!ti'dQ5n!u]$!s-$!v\,oQ!vW,o!vW&o!vW,m!#|T15j!vh;1[!vB0!vv3!t]%pO1S5q!t\$!s1$r!u73p!uk'rQ5q!tt,s!tt-s!tt&!w#+Q5p!#~X>!s41!#=j&i2Z4Hms!#|n$Zi2[4Hwok!s4$[f1!#9T+5H!#3H/!#34-5U!|8-<!#7y%\O1!{Y+O2S5t!#7k,!sD%1d!v0%!#54&^!vB+!#5K/^!sO-!#5K3S5u!$7+05t!$-S-5u!$7+7[f]!tl0!$/-5D!sL'1df]!tt-!~#2!sA$S5v!s2+!u10v!sd-!u14!tC%2Tfaf`f_!#3`:!yh,^Q!#3N4^!yh,wO1S5x!yh$!s1$y!yh3w!yh'yQ5x!yh,z!yh-z!yh&z!yh,w!#:_2!#Fz+!vm-_!vmH`!vm%`!u#%{!vp9!sD&|!s2+!vp0|!sg+!vp=kQ!$+s$[fb!te-!$+j&!s=2O2g01cVS5}g01diS5~Q1[fc!tx%c!sF&eKS6!#Sw$!sA1!sv$!s2$!s@&O2!ua&!sL/S6!z`$!s>$d!s>%d!s>%2Q26Q!t$+e!sB%e!sB%!t{%!s5$!sC&O2S64!#Cr2!va7g!sR%5!s2+!#@M$6!$7q&65Q1d!s@07!vg7!#s{$!sG%8!~o+!tz%f!tz%f!t8%9!td&66!wI2!ti4i!sW%:!s2-;Q28!}z$1wQ!s3$O!$'W'rfj!sJ%<!#{Z,rfk!wB%!#uj0l!sP%=!#yw16>!#{S0rfm!#xr56?!$&90y!sR,!$072S6@Q2uQ2xQ2|Q30Q31Q32Q34Q37Q38Q39Q3:Q3<Q3=Q3>Q3?Q3BQ3CQ3DQ3FQ3IQ3JQ3KQ3LQ3OQ3PQ3QQ3RQ3UQ3VQ3WQ3XQ3YQ3[Q3^Q3_Q3`Q3cQ3]Q3dQ3TQ3eQ3NQ3fQ3HQ3gQ3AQ3hQ3;Q3iQ36Q3jQ2~Q!#y3,p+01G!vJ6p+01H!vM%A!#|F'6B!#__A3lQ3mQ3n!#w00yO2S6C!s:'~!sC1vO2Q42O3S6DO3S6EO3Q45O2Q!#w2'S6FQ!#w0%!#t50;f9!#tF55O2S6Gf9!#tF,6H!sP,@!s@1I!#vV6!s+%<!sP/!t93?!#uO/6J!sR/O4S6K!#vq9!sm+D!sX3L!s73MO4Q!#v3%!#ioX!#qg$!#qT$s!#ix+4r!xE%NO3S6OQ6NO3!#oG/!#k4_6N!sr$!#m,'6P!suD!#k;9\Q!#uG9;O6S6Q!tvb!#r3$6N!ujK!#pNl4[O2S6R!v?+S!#qPl{!#y''!szD!#pbD!#o},y!#nU+S6T!s,%UO8O8Q4{Q4|pB212!#cC$!#d^$!#lZ$!#lR$!#lJ$!#lB$:!#m$$!#lx$!#lp$!#lh$!#l`$!#lIHw!#9$$f4f7O2S6Vf7O!#]L%wf8!~\%WQ50!#kw-:O2S6X!#kt&wQ22f9O2S6Y!#l%%!s3$ZQ!s%$!#kO4S6[!s51\!s51]!#k|i!#kv'p+01I!#ky%S6^!s8-1[!s0+!#kx3!#<0'!#l%428fNfUfwf|!#k{RC!x>$B!#gL$!#gz$!#h?$!#h\$!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s2-M!s+$N!sJ-O!s\-P!sn-Q!t$-!#ip%!s+$!#ie%!s+$!#iZ%!s+$U!s+$!#iD%!s+$[i2\2H!#j+$\!yp$[i2]1H!s1$]f0O!$e/$d!#@4$[!#@4&_!#@4&7!#@436:Q1d!#?w&`!#?w-`!#?w$6<Q6>Q6?Q!#><~!#><h6Bp-!$7{DQ!#<h:!#:w5!$2A'D!$1z0S6af3!#;q-b!$2l16G!$39/6c!sF,@!s@1d!#=B6!$5b+6J!tH1!#<p+C!sn1eO4S6f!#<Lg6O!$%L+12Q4ZO1S6!#H%%h!#<FQ!#;qE_!#<;Z!$-nEsO2S6iQ4RQ6h!#:;'j!#<s:=O6S6k!uK-!#8f&l!#8fy@!#8l$i2^4__p!#qA$^!{'H!#9$$6Vf8!#8w%6W!#~P+;O2S6mf<O2S6n!s=&1sf;O2f>O2Q!#8:2o!#8:i!#}8%!s+$^!#8F%d!#8&'}O2S6pQ!#8I0d!#8Sjy!#}PS!x'$!#8S~!#8S{!s+$!#8M%!#8H+i2_1bn200212_!#R1%11000!s'$f4O1i2`2b!#93$`!s+$_O1!#>k$p,2WBO2S6qg01eo!$[`_Q!%&_3g!%&_$eQ1Q!#U]$!#Ud-!$}w$P0Q1i!#Us&rfDf>fbg01g:fgO1g01hOS6sfgO1f0g01ieS6t!#vM%f!${_&!#j9%6uO2!sA$RQ1=f0Q1Z!#VC&1S6vO!$1R$_faQ1SfDQ6uO2S6wf?Q6uO1O6Q!s~5b!s~&x!s~5d!s~'y!s~+_!s~&xO2S6zf?Q6x!s~:f!s~&{!s~5!v0,!#i7%S6|!t0+^!t0&{O2f?Q6{!t,$!#V5'!va&}!#V5/e!#V56!#>Z%~!#V5170!#V52g!#V5571!#V58g!#V5572!#V5~!#V5rA!#V59B!uP/S73Q1N!#T|&!#?5+:Q1Nf1O2S7!#<vDm!#KQ/!#9S@S75!#8C&!#It%0O2S76!#Ia%1!w807S77f0!#6P%CO1fvO!$/O$!#5C~!#5CuQ6}Q70Q71Q!yX~!yXj7!$mO&!y%4!#C3$!y/$2O2S78f1!#C=,79!#C6`c!$EY/!$CM%7:!#@y&7;!y{+7;!#@PHS7<!#?I'f0f!#fj$f1f!~41!#>_%S7=f0!#cm-!z1'OO!$6I$!z1~!z1x!#jE$d!$wf%e!zA~!zAv!#DdD!#cP1!#cE+|!s+$}Q41O3Q6DO3!#c73!{8,F!zqDU!#Ije!$S+D!$R/Do!#^@et!#\dpz!#\d,7>!s1'!#Jy|S7?!y,E4}Q50Q52Q53Q6Y!s%'ZQ6ZQ1xf9!$p?0!s+S!#JlaS7@!#\1-C!#\1&7A!s8-1i!s0+_!sL+!$I8J!#4b&ofqftfu!#JgR!#3M$!#<J~!#<J~!#<J~!#<Jo!#<G2!#B@E!#V5U!#V&$!#X+,z!#X1-!$XXY!$^f-7B!sz$!#CwDCQ!%CT'1s!#g1$xf0!#SM$7DO!%CT+!#EF$EQ1xf!#Sl%7F!#D>2Gf0!#Sr%CO1fs!#D>~!#D>~!#D>-!zl-!z~%!zr~!zrKfH!$t5$7H!#=&-!#ZkE!#yZ:qQ3zO1S7IO2S7J!#yb9t!#yb%O3O3S7K!#=N$!sv;7IO1S7LO2S7M!#>D3!sK%u!#zZ&7N!#>F5O3S7O!#doK5!s6'Af;!#Fu-PO4!#do-!#yN2:Q1Nf6O2S7Q!s^1Rf;!#dv+!s@0S!$rj=4!s62;Q4DO4S7TO4!sv,!sH3!tX-;O2S7U!t>1VO4S7W!sO,?!sE1X!$rG%7Y!#ege7:Q!#eO'!#Ib$8O2S7Z!#3['[!#?iC!t3@QQ4RQ!#JT,\!#ehZ\Q6kO7S7]!sgZ!#eq<>O6S7^O7S7!$r/a!#76$Q!ub+`!#Dt~!#DtM!$%'EcQ7ZO3Q4gQ!$rS%iQ10Q2zO1O3S7a!uI+b!t;Dy!vbd!$mS'4O2S7!#:}+d!#GUN!#<>\!v/+:O3S7e!tM+f!sdA7eQ4gQ!vI+!$m{8!#H_zi2a5__x1!$kt$!%?M$A!s+$^S7g!#8wJ1wQ1hf1f9O2f!wB$hQ1wf9!#V[$i!#>T+<O2S7jf=O2S7k!#?/+<O2f?O2S7lQ7j!s%,1xQ1hf8f<O!%=~$S7m!#It$Q22!sj%nQ7!#ma&22Q1hf<!s>%oO2S7pQ1xQ7o!sa$!$lOc!#J[la!#Ja$!s+$^S7q!#nR-C!#nR%Q!#Jg0d!#J]GQ1O!#J`,!#KC&p,2P0fffofqfsp,6Hxbeg0!#JnHP1!s+$!#Jz1!#Ax$!#C--U!#A`,!#C-~!#C-]OQ!$hH=E!$Vw%5T!$jG+5T!$jG+f!$f}2!$X>'!$Cn27r!$Y[>!$Wb37!%jM'<Q7s!t?+!%VX91!%,X,1Q5RO1S7tO1S7u!su'v!t&/w!t&-w!t&+S7x!$PH0!uT&!$N4%!$dD\0O<S7y!$NX%!#mm$0!%lN+4PO1S7z!%lN+7z!%lN$7{O2S7|!#my'WBQ!%V='!#n#$2O!$Oy%63!t+01!%mT,`O1S7}!t+-}!t+&~O2S80!t+8f!t+'S8!$Q&+!t%5aO1S82!t%,82!t%%83O2S84!#p&1!s{%1S85!sy5YO2S86!#r[%f!wk$87O3!sJ0cO2S88!sJ$~!$/Z2O1S89O3!$l/$!#4<$!v5$4!sh&!s^&d!t&':O3!sL&!$jF&Q5>f0Q3lQ5;Q7~!s/&83!s/&1c!sA'{Q5=O3S8;O3S8<O3S8=O3O2Q5?O3S8>!u$,!#OO$8?Q1SfG!s2%@O3S8A!#6',W!u#%!u'%!$rdCFQ5Ufg!}#?!$Ks-!|8&!|V$O3S8B!s7'w!s7&C!$Ly0!t$&!wb%!zl:!zd$O3S8DO2S8EQ!y4'69!y:8!z5$O3S8FO2S8G!z%8g!{/1!sj4!yv$O3S8HO2S8I!yj2!sd%!sb56uO2S8J!yg&g!~V$!yd06xO2S8K!yd,gO!$P`+O1!ya6_!ya'!s[%d!s|'!y^>8F!s/'H!s/&6x!s8'D!y^&LO3S8MO3S8NO3S8O!ya+P!t>'!yX$Hf1!$sC%!yR<Q2Tfifhfg!$YXDf!$YX5!|V&O2S8QO1S8RQ1dQ!s1%S!$YX18Q!$YX%8SQ8R!$YX'8T!$YX+8TO1Q1_!s-$!$YX%8Q!$YX<!{T6HQ5Ufi!{T?h!{T%h!u'%UQ8BQ!{;4i!{;:8E!zL8h!zL2x!t65V!sk-!{99i!#6<+W!zX/!z|4i!#4i&X!sM0!zu'i!#4Z$Y!zx+!zn/iO!$Ve+O1S8Z!zq5!$>Y$!u4$!uP&S8[!{+3!t3&\!{//!z:2J!#4l$]!z=;!x&5IQ5Ufj!$}R2!x&/!u5$!$?o%!x#8j!#<ih1O<S8^!~|2!#4m$_Q!we+x!ta4!sW/2Q!#4o$`!x\8jO!#4o82Q!#4a$a!xc2!$[/$8b!sW6!#4d$c!xm&j!#4d22!#4d%d!xt,j!xK%!tR%1!xq;!yB/!xH'!sk%d!t4'!xk61Sf3!xh%eQ1SfK!s2%f!xt9Q2Tfmflfk!#4'Dj!#4'5!u7'2S8gO1S8hQ1dQ!s1%i!#4'2g!#4'&iQ8h!#4'+j!#4',!%8#$!s-$!#4'&g!#4';!zy1KQ5Ufl!%'o2!zy/k!y>%k!zy<l!zyi4O<S8k!y904!zy&l!zH8lO!#4k5l!t|%!$ak$8m!su05!{?&n!su8!$aI%O1S8o!zi25!{B&p!{B2!sY$S8qO1S8r!sZ4!{E%s!{E&m!#4#$t!{H/5!{H&u!{H,m!y7%!t[%1S8v!{K;!u_$!u{&S8w!{N'!sq%d!t='x!{Q;6!{E%yQ1Sf!$22$8z!{Q;1Q5@!v-3!w^${Q!vI+x!u+&!tJ'!#3Y06!w@&!#IS8nO!#3Y86!w=&}!w=2!$x,&!sT3!w7%~!w7&n!#3V26!w4%90!w4,!$y#$!sw,!w19!wZ/!su&!sk&d!t4'!w'97!vw$91Q1SfO!s2%!#@c7Q2Tfqfpfo!#3TDn!#3T5!${5'S93O1S94Q1dQ!s1%5!#3T193!#3T%95Q94!#3T'96!#3T+96!#3T$9!&?1&2Q93!#@Y<!~O]7O<S97!x208!yo%98!y>8p!~O7p!z2%!sB$S9!#Hg09!z5%9:!su8q!~O+9;!yb29!z8%9<!z82!sY%1S9=!sW4!z;$9>!z;&q!}5$9?!z>/9!z>&@!z>,q!x/%!s}+A!zA;!u\$!ux&S9B!zD'!sq%d!t='C!zG;:!z;%DQ1SfR!s2%E!zG9!u{1!wS$FQ!v>+x!t|&!tB'!sW1:!w5&!#DU8r!~D::!w2&H!w22r!~D8:!w/&!#E2$!s|%!~D0:!w+&J!w+,r!v[%r!~DA!wR/!v~'!sk%d!t4'!v{9;!vo%KQ1SfS!s2%L!v{5Q2Tfuftfs!~BEr!~B6r!~B,MO1S9N!~B$!s1$O!~B3M!~B'OQ9N!~B,P!~B-P!~B&P!~B,M!$~O>!u`&!y$&Q!xO8s!}U7t!yC%t!u1%R!x:0=!yF&S!su8u!yF:=!yF&T!yF2u!|S'U!sW4!yI%V!yI&!%nL$9W!yL/=!yL&X!yL,u!w?%!s}+Y!yO;!uY$[!uY'Z!yR'!sq%d!t='[!yU;>!yI%\Q1SfV!s2%!#KA5!vp,!tf$!s}%!}51>!vm&^!vm8v!vm:>!vm&_!vm2v!}58>!vj&!#J:$!s|%!}50>!vg&a!vg,v!v>%v!}5A!w5/!va'!sk%d!t4'!v^9?!vR%bQ1SfW!s2%c!v^3Q2Tfyfxfw!}3Ev!}36v!}3,dO1S9e!}3$!s1$f!}33d!}3'fQ9e!}3,g!}3-g!}3&g!}3,d!}3=!xc$w!xc%w!xc4@!xc&h!xc8x!xc:@!xc&i!xc2!sV$S9jO1S9k!sZ4!xi%!#H[$!t&%!xi0@!xi&m!xi,x!v^%x!xiA!sL/S9n!sx,A!sx&o!xv&y!|Y%p!xy;B!xm%qQ1SfZ!s2%r!xy5!tE'y!tE%y!z0-1SfB!tB&!#I-$dfz!z:?C!t3%tQ1Sf[!s2%u!t?1Q2Tf}f|f{!z8Ez!z86!%6o'S9vO1S9w!z8$!s1$x!z83v!z8'xQ9w!z8,y!z8-y!z8&y!z8,v!z8=!vD${!tW%{!vD-6z!v:&|!wV%z!v=;F!v1%{Q1Sf^!s2%|!v=2!%6U$}!{E%}!t3$!%5N'!s<0!t\%!s9$[!s9&!#QV$!sL/S9}O!%6P&~!s>%~!sQ%!%6M+p+01@!sB$!s0&O2S9~!t-%!sB+[!sB,:!%:p'!%6Y=p!$Y9&S:!s50!%5|$:!%:E&:!tE'!sC/3!%6b6!#TT0bQ5Up+01D!%NQ$:4!s@+J!#TZ$f!#TI7!sY,O3Q2Tp+01Gp+01Fp+01E!%Kz=!%>^/\!sm&]!uj6D!z^+:5!%Go'!s?&!sI3O2S:!#K-,:!#K-%:!#K-+:5!zK9i2b4Hms2!yJ$b!s+$!%9h'p!$]k$!tE&!$]u%!wv$:2!vi/!vR08B!v91!%:5:!vF$!uU%7!s518Q28!%>x&!s3$O2f=f4O1!#62/M!#7D$:9!#7D1!t12!&Px$::O2O1S:!#KS2M!#7S$:!#KS1!s_+O1S:!#KV2M!#7S$:!#KV%!sR'1S:!#KY/M!#5C$:!#KY+!sP&!tg/O1S:!#K_'!t40N!uU&B!uUAGO!#9|8N!uO&C!uO5G!tG'D!sZ4!uO%E!uO,G!#:#2N!uL&F!uL0G!t^1S:G!#:0&!|%&Kp+01Jp+01I!|%6!{y5H!{y9H!{5+!{v/H!sF5O2S:H!{v-H!{v&!sG-!#72+!uR'P!w9&I!w9AI!w9:Q!w9&J!w95J!w9'K!sZ4!w9%L!w9,J!yb%M!w</Q!w<&N!w<0J!ta+!t-+OO3!y`4R!tf&P!tf5K!v,&!tc1R!tc&Q!tc,K!xv3R!t`&R!t`0K!t`+!&Og$:S!xv%!xt&Op+01Np+01M!xtHL!xt9L!xt8L!sF5O2S:!#sO,:!#sO%:T!xt?T!vM&U!vM5M!vM8U!vM&V!vM,N!x2%!#Lu/U!vP&X!vP0N!u++N!x2'YO3!x02V!t0&Z!t0,O!wW3V!t,&[!t,0O!t,+O!wW%\!u5%!wU$Sp+01Rp+01Q!wUHP!wU9P!wU8P!sF5O2S:]!wU-]!wU&]!wU?X!ur&^!ur,Q!ur3Y!ur&_!ur0R!tP+R!ur%`!s\$6tQ1@Q5hg01jCS:a!%`y$kLS:bQ1[!ud,S!ud9S!sr%c!ug4S!sI3dO1S:eO2S:fO1S:gO1Q:fO3!%me$:hQ1@!wN&Wp+01Vp+01U!wN8f0!vS+!%6f$_f0!vQ1S:iO5i2c1fpB012c!u[$NQ1h!w-$fO1g01klS:jQ!u[$!ts'1S:kO1S:lO2S:mQ1N!t_JQ5hQ!vW$!su,T!su%n!v^,T!v^9!}2+S:o!v^0T!sI1S:!#_w$:qO3S:r!vT&!%_q%f0!yO$r!yO3i2d1z!uy$d!uy'_!uv$S:t!uUN!t5'!v_'qO1Q:jQ:nO1S:u!%/\$!tE/!t@0:d!vgX!vX$:o!%w?$!ud$!tR/!v?':uO2!$c/%!#4s3!un1!xS'!t[_Q:p!t\?!$\I$!t[?g01lLS:v!#DC%!tK%fZ!sX$!s'$Q2]!tv$Q:cg01mi!%+m_O=g01o8S:w!#IV,!uf'!t=%!#w2/r!#Ip%!s=2Z!t|&!s=%fff?O6f!#5}$f9fN!%&n+rQ6{O2S:x!s6$R!%&c5!v9/!%&c%S:y!sh+!tj%6{O2Q:yp+01MQ:xfm!%&x&1SfZ!t1&zfEQ6{!&9\%5>Q6{Q8O!#6P$!sF$|O6f5f1f0!tl/!$;d%^!$4d$:}O2S:~!tz3!x,+!tp,;0!tp2:}O2Q;0p+01OQ:~fmQ:}!tp,!t#$;1fEQ:}!tp,:}!tp&O2S;2!%-E-!tg+j!tg%;3O2S;4!vc7I0Q1k!vc7;5!tq2;3O2Q;5p+01LQ;4fmQ;3!tq,!t1%6fEQ;3!tq,;3!vc';7O2S;8!tt8n!tt&9O2S;:!tt3o!v]6;!tj39O2Q;;p+01KQ;:fmQ;9!tj-!t#$<fEQ;9!tj-9!tj+=O2S;>!tj8q!tj&?O2S;@!tj3r!tj6A!tj3?O2Q;Ap+01JQ;@fmQ;?!tj-!t#$BfEQ;?!tj-?!tj+CO2S;D!tj8!$>'%;EO2S;F!tj0!tJ$WQ;E!$9>$!th%G!th3!s_$HQ;Gp+01IQ;FfmQ;E!tk-!sG$IfEQ;E!tk-E!tk+JO2S;K!tk8u!tk&LO2S;M!tk8L!tk/N!tk3!s_$OQ;Np+01HQ;MfmQ;L!tk-!sG$PfEQ;L!tk-L!tk+QO2S;R!%6>,p!#>x';S!%6A-!{e+Q!%2x4U!sV%T!$S?0S;!&b'1!sR$V!%6J5;V!%6J7!sU&O!%'?03S;W!%6M~!%6Mro!vS920!uP/S;!%H|$!$s+5!%0-dg!$dH,;Y!$]uCm!$]uCmQ;Y!$\h$!%0^G;Z!$[@&x!%0^$S;[Q1!%7p+1!#f1+!s8&!zY$\Q1xf2f3O!$Z/4!%15+;]f!$rw%21!#C@&21O1f_p+01eO!td%!$s-~!$s-v;SQ;UQ;VQ!{Q~!{Qj;X!$a'%!$z}l!$j^83O6!$zk1z!z>HAS;^!tq&21f1Q7DO2Q7F!yb4AS;_!#j1%s!yh,O2S;`!s5,p+01bO!%8$~!%8$|!yk~!yk|!s%>!$xn2!&m8%Q40!%7e~!%7eL!#7<Ba!$lr&`Q!&dK-;a!t$Dz!tJa!&c>$`!%miJ!%99~!%99Y!#:5;!&^t+S;b!$ov~!$ov$!#3f&c!%9WJ1RQ1Nf2Q1hf9Q!&\@$Q1xf3!%-t$;d!#;J-;O2S;e!&\=+!&\3'6X!&\3~!&\3IS;ff!%:3+21!%:3&;g!s8-1i!#=-3!%:3K_!#6p,^p+01`p+01cp+0!#ZF$e!%^,~!%^,~!%^,P+01E!#7`~!#7`t!{W'!#FFp7:!%k;9!$|YE!&%a$!$|Y%;!%i|';i!#F>Jj!uJ&2i!#IP&~!%Ov$S;k!#Kb/!#El'!&9;$!{Z'!#bZ&f}!#>y~!#>y|f=fvp+01!zM$Bp+01Ap+01@OTQ:lg020@S;m!#`z,!zn~!zny!#F:U!#M<+7B!%@ZC;n!{&$6Q7E!yD/S;o!y>/!#Kx$!%@$~!%@${O2O6Q:eg020^S;pQ:d!#EE~!#EEw!#=Z>!#EB141Q6DO3S;q!#E:;!%>TA8Q4@!%>?4!s2+!sg+<f8!sf06G!s7,?f8!%{^/!s?'7Q!s?1O4O4!#6zc!&zj-;r!#C3C!&7cR:O6!#EaE!%;y9Q!#O~1!#G;[!#Xu'!sra!'%L012!%#X$;!$Lk$!vb't!#HGe!tTK2VO2S;!'%p';!#H;C!%:cf;i!toA;h!%=^21:O1O3S;w!%:;1S;x!s,%y!#ICw!%9x&;z!%9xBx!&t,%;{!#]F%22f8O2S;|f9O2Q21f;Q1xf2!'q9&!&~L-!#I5'!#?$'9f:O2S;}!#aT$;}Q35!#^%5!#IH~!%8f&;~f0Q;`Q!#I30!%\%J!sT%d!#__/`p+01b!#HvW!&9R~!&9R{O2O6!#z~%!#yT$p!#yM%!#z~?kQ:fO3S<0!#zy-:mQ:t!#zd0eQ1_Q<0O1g0223S<1!sd-O6Q1i!sC'3?S<2!sC1!tcJ:h!$/8,h!$/8%h!#|=2e!$0Z%:fO2g024LS<3!s6%!#>,~!#>,~!#>,7!s%%!#>317JQ4!#\D4S<4!#>37!&:n64!%R},<5f:Q!&:Y$S<6!#>/+!#>^%!%Ud07Qf:Q4BO4S<7!s},?!&:]/<8!#>$e!#mD$!&87+<9!#9z`!&Py,;uQ4cO3!s'&!&Ld'ZO2S<!#<ehcQ4RQ!#;+'!srD!&;{Z6k!tVA6h!'<x/!tXFm!#>Ie!#_j~!#_jQ!ywE!#=x,S<;!#`2+S<<!s/'=!#`D~!#>3+!%Q&Hxf0f8O2S<>Q1!&Pv&6f1O2!s&$4!%~_$2f7O2Q7kQ21f?Q1xf<!#`d$<?!$WA%!#`f%5!s5%!%Pd%<@Q<@!%Q6%!&?^%<AQ<AQ21Q;eQ1xf;!#>VYS<B!#>ei!&@&8!#>n3d!#>x<!$<''!%PM'28!#?+5f_f[f}!#>~a!#=X$!#qS~!#qSv!#{F/!$B_-!$Wi+SO1!xy&e!sU2:g!sN%:g!sG'O3O6i2e3A!|3&ei2f2A!$:m$f!#FD$!'v/'1012!s/$0!$&n$]i2g3A1!$,K$g!sS+1!sS;h2A!}F%h!sR=i2i1a!ua$i!s+$!&B`$]!s]$b!s+$[i2j3Hol!s3$j!&T7+p!$Z[&[p!$Z[23!$Z[<Cp!$Z[9:7!sz&!$ZC$<C!$ZC,!s3$O2g025]S<Dp+01Ip+01HfMp!$^V&GQ2]!$DH%FQ5]Q::O1S<EO2S<FQ::Q!$=K3H!$=K%G!$=40e!$=K%!s=2M!u1&!s=%fYf2O6fE!%%y^MO<S<GeQ<GeS<H!v5%1KQ!+I[/Q!+I>2!&EX3!v&$Q1BO5S<!v2$GQ1Qp!$[E%:e!sxF!s],Q<!s[&3ag0276S<JQ<E!xE%!s1$Q<EO3e!s5%g028PS<K!s[$!s?%fA!$MI+M!$ye$<LQ:;O3S<MeQ<Me!$6$+e!$?_$<N!$5r-:D!$5h'<O!$5h/H!$@T$<Op+01@Q<Nf`!$@T,M!ss&Pf8Q6{Q:!s3$QO6!t]&<PQ:=!u/&!s5%!$A{/!u8$S<!%IS$3ef9f4O!$R{&!$_D%d!vp'1!sm,!sA'!se&S!sB%!uW-;3O2S<TQ1!$?^=G!$?^1<U!um2;3O2Q<Uf~Q<Tf`!$?[,M!t-&Vf8Q;3Q;7O2S<W!uj,V!t;5!$aH&<X!v'-!sN2!uD&Y!v'&!uF09O2S<Z!uF3op!$`V+!u<'[!u<39O2Q<[f}Q<Zf`!$@,,M!s|&\f8Q;9Q;=O2S<]!u<,\!t1,!$d2$<^!u2-!sD&!u&&_!u$5?O2S<`!u$3r!u$6a!u$3?O2Q<af|Q<`f`!$@C,M!s|&bf8Q;?Q;CO2S<c!u$,b!t1,!u$&d!u$-!sD&!u$&e!u$5EO2S<fQ!$>o3J!sA&g!u%,h!u%3!sG$iQ<hf{Q<ff`!$@\,M!sD&jf8Q;EQ;JO2S<k!u+,j!sl&I!sN&lO3S<meQ<m!tm1LO2S<n!tm8!sA$o!tm,p!tm3!sG$qQ<pfzQ<nf`!$@^,M!sD&rf8Q;LQ;QO2S<s!tm,r!tm,!sN$tO3S<ueQ<ue!$@n/!$kS$<vQ2oQ6!#BD%S<w!$@<5I!$@<5<x!$@<;I!$@<5<y!$@<~!$@<rb!$@<8!+Ny$!$@<'<zQ7CQ!&0c,d!#od$U!#od~!#od|!#`e,!#7i'!#C?$!s5'!#aH%e!sP,<S!sI%<S!sB+<vQ<wQ<xQ!xa~!xaj<zQ;jQ!#{,+1d!#{,-pO!&L&~!&L&~Q22Q::O2S<{eQ<{e!$=g%hQ::!xJ028O2e!sA,!x;$!s:$fi!#P1&!$v|&!y&1O!s^,<R!xs&OO2efu!y[-o!y[1!s5'!|_0F!#_~&!yj/_!yj&_!sQ&<e!sJ&ft!t,-!#4r-|!$1:'!t0$!+Z;$!sy/e!sy&e!sB'fs!sD'!+ZU+!t~-w!s5,Q2!#Kt/!sV+<Y!sO%<Y!sH'fr!sG$!$zR/e!s9&<RO2eO!x}%!#JU5!#JN+!&f8-1!&f8/NfC!#3_%!&f4%!#dD%!$$T$f~!%0G;9}!$mV1f}!%0P5}!#B<%2S<}!$g2'!%,^/!wr%S<~!#e;+<~!#e;$<~!sG'Q<}!%$j8e!t}K!%2F$<}O1S=0Q1d!s1&1!%1}1!tt+=1Q=!$g&'S=!$dK'iQ=2!tl%=2!tlEi2k4Hfr!%jR$ki2l3Age!s3$l!#PKDm3Alt!s3$m!sS'1!sS<n3A!#[/%n!t$Eo3HK!tb%o!sSC!yf%!tNEp2R!sx%p!sR%i2q1x!s}112q000i2r1e!z%$ri2s3HW!#5`$si2t3Hk!'mG$t!{2-!{+%t!#TG>2!sL'Z!sX%i2u3Hw!ti%uf!#lm$9gQ5C!#Js$26Q5O!'ML<[!'ML+5!'P75!%4x%!s>51w!s2&!'R?,Q5g!%5h$!sU/!'K@%6!sp6^!sp-^!sp1!%5\1!'`1&`O1Q!'_r6`!'_r0=3Q!'Hp+!'_r3!'IS$=4Q=3!#7S%!su,!'_r1`O1!sL$S=5O2Q!'_a$=5!'Il5O!%6t&=4Q!'J;:!|9$S=!'KU&!'KB/!v4-!tm&7Q!'KB6=7Q!'KB=S=8!t>1!%8-6cQ2]fb!%8'$=9!s=+AQ!%8'&5WQ!']+2!sV&O3Q2Tfefd!sk$!%7w:!%?Q/hQ5\fbQ!'ZJ-b!uW%:!s,%;!#6#&[Q=;!'ZM4=<O1S==Q1dQ!s1%>O!'ZME=<!#5/&>Q==!#5/&Q!'ZM+=!+o&$!#7z/hQ=?!y\0@!#7j'Q=!%=@$!s-$!#5~+A!#5~,A!#5~%A!sG'Q=?!wS01Q=<!wd3!%Bs0!vE+!x|-b!v$,BO1S=C!t\$!s1$D!u72=B!uk'DQ=C!tt,E!tt-E!tt&E!tt,B!tc1!u&1!#8&&pB112Z!s+$!%;T%!ts/_O!}j,=6!z3/!yw05W!y^-!'ZA&b!~1&S=F!~43b!~42GQ1d!v/%!~4,=:Q=G!}}CbO1!sL$S=H!}},H!}}@:!t:-!}}4S=I!'[70=F!'Vm-=I!'[79c!#4m'!'WB6!'UK'!uj/JQ!'U>'!#4x4!'U0$=KQ=!'mlCcO1!sL$S=L!uy,!'m[?=K!tI-!uy4!'\#'gfffe!%K7B!~d$d!~d0d!{?,M!~a-M!~a6NO1S=O!{_$!s1$P!~aHN!{t'PQ=O!~a7QO!~a7Q!wE0R!~a-!%0N$!s-$!|k,S!|k-S!|k&S!sG'Q=Q!~a3N!#Ar8f!']a0e!y?Ef!y?2TQ!&3d'!y?5!'$/$=UQ=T!y?CfO1!sL$S=V!y?,V!y?@U!tI-!y?;!'^N+h!uR$!'^H,h!uc'5}Q5~!uU&!'l$0S=WQ!%~~'!#?/$!s8/1!%|y'=WO2Q2D!sD/!#?y$!s|%j!#?L1!%}:$!%Nq-!sM$k!tK2XQ!%z3'!t9%kO1Q=X!#@6:!w?-!%w\$=Y!t#&m!t#2Z!wTCmO1Q=ZO2S=[!wT,[!wT8S=\!wW'YQ!%up+8O2S=]!wZ7!'_61!to$l!to2^Q!%{#&!#52&\!x?&<!ua3n!sL%~!s2&!sm0_!tX+`!ua<nO1Q=_O2S=a!ua,a!#@t7bf0!#6|/`!#6|/b!#6|7!tx-o!tc%c!t{&o!t{2!+ph+!}36!u'2oO1Q=dO2S=e!u',e!u'6!w9'f0!tb9q!v\-q!#5Z0!t\Mr!s0&[!s0$!si/S=f!tn,f!tn<!%QS1!th$!%h:$=g!t$&t!t$4h!#v8,!s3$O!'dj,!%ga%!'5X,v!u`%!'5X0w!ss%!$$0-!'5R2x!#dp4!'5O8x!sr2!sO$!#dg~!#dgpR!v>6p!#~C&!uM+!'$-\~Q43O3S=i!$o?=!$P};3!$9?/!$9&'=j!+[S$!$:?$cf:Q!$9<$!'Mc<!s+&Df7!sm/k!s|1lO4f2Q6e!$:,dO!tg$gO2S=mQ4g!'`#M!$:5J!s2&sQ=mO3S=nQ6NO3S=o!sE&6N!s?$!'d9t=!+TL'=p!$:IM!'Me$!$5p~!+LsGxf5f8O2S=!}|$!#3}$1hf5f6O2S=rf9O!$LP%!s6$s!$6#$Q1wf:Q1hf6f7O2!$6&$6m!s%$!'_00=t!$5&:!~u$!+L'gp!%4=$!+L-&!s5'!%I0'!$4s6!#7\&!$4|3!$4y+28fcfN!%DI$C!'%~~!'%~~!'%~O!s+$!'Mg%i2v2_!'_1$v!#]|$!#^P10!#^P7!'NA,!#C/%lO1Q=^!#@L+]!#;-3=c!#=^%O2S=u!'_\,!s3$!#:i-p!#:i3q!#:i6r!#:iDs!#:iJs!#:i~!#:i~!#:i$M!#:i9N!#:i1!&ktG!'abM;Q7PO4S=vf3Q7R!&z836G!&yW-f;Q!&yY$!'wL:!&z'-=w!sr+=k!s@1x!&|j,!&zl$!$dh-!&zYe=oQ!'a&S!#8bD!&yWD7!#9+~!#9+3!&r'/!&r$O!#92%4f5O2f8O2f9!'qo+9Q=r!#8w$7lQ!#8e}!&p5/f!&p2,OO!&p2%!#9''O!#9'0!sG$!sQ,[!s0+!#95ZNfU!$G%$@!#95R!#7[$!#95~!#95~!'_v5!#x_<4O!#q:$!'_k+6qg02:@!%Yo_!'_^4m!'_^$kQ1Q!&Uo,!#W#%Q8bfJfDfhg02;KfmO1Q6sfmO!%We/lQ6!'_57k!$8f-fgQ1SfJ!%gI$=yfEQ!'_22lQ6!'^|7!sm1e!sm&xO2S=zfEQ!'^y2lQ!'^k@kO!#^A$!sw'd!sw&{O2fE!$A@&!'t~~!'t~>!#3:$!%,-T!%KyCg02<`!#8,U!%<s$Y!#I?'{O6S=|!#7>CB!$Y;Cy!%M6'!#7XH!v9&;!&bi$Nf!+Z^%=}g02=DS=!,@?%!#={$f2O2S>!&5r$xQ22f!,<O$f3f4O2S>1!$Vh9!#6_'!$2Q'@!#5',fOfUp,7Hwnext0O!tr%!#49$!$76~!$76>xQ22Q2@!#@X%@Q!&b7+e!'}%~!'}%t!#;v+!'^Y8!'^O$;O4S>2!'^Jf!';w&4wO3S>!%E/'>4!zv+>4!#?0N!#>--f0!'12$!zB$!$^H$f1Q1h!%TV3!#=f1f0!#<-5!zE%IO1fO!%TV~!%TV}!#jh$jO!,Us$!zV~!zVx7?Q7@f0!'z/1i!s0+_!s0'!'VGOIO1fufwfzf{!'VG~!'VG~!'VGQ!xc~!xcv!$I-/IO1fy!$I'~!$I'}!w>0!'Rk~!'RkZQ!'Rd'!+6VI1NQ!'Ph,!'MOD!'LdD!'L7D!#Q?O!sH;!'Ja~!'JaM!'Inf!%5Qf!'HSH!#hp$7aQ4l!%[E'!'H^~!'H^4!s+$!#UPW7hQ7i!#U-%!'Gl-!'G[$!'GQ'!'G='1~Q2}!$oV&O2O!%5>^!#V;~^f0Q!+6a<!'G8RI!'G8&lfu!+6`$!'G8~!'G8~!'G8~fK!'<6%5V!'G8,V!'G8+!'#b1!'4a-!$+f'2@O2S>6!$+`,!'FT:!+xb$!,uL%!s$,S>7!tL,>7!'FA+>8Q!'FD3!'$^-!'5Z-!'E14G!#V'&!$38$!&BQ0!'F1,!$y,$!-3V'!|7'dO3S>9O2S>:Q1ZQ>6!sj+xQ!ud/!s|+!'EU4GQ!'%?-S>!&PJ2!'EU-lO1S><!tV,><!tQ&=O2S>>!#Vl1!'#?$>?O1S>@!s|/!'EN%hQ>?!~R-!&@z+!'EJ-lO!$%s&l!x5+A!sT%!#3--!$W&%!$1{%>6O2!sr1!$/U$1S>BO!&\X,!#n=$!'>~,>9!'EU&Y!'Ep2>=Q8=!'gj$O!'EU&!t2'?Q1SfMf!ue$CO3S>D!#4&,!'7^,O!'EKFLQ5Wfm!{:<>A!$1s,!{'$!zX$O3S>E!'0$4m!zH:8EQ!xX4!z,5O3S>FO2S>G!yt$A!yt/!tU-!s|,G!yt8m!{F:!yq'!yi$O3S>HO2S>IQ!'/00!'=4%hQ8q!yD9!'=:,m!yD+m!yD&!yA?lO1Q>A!yA,KQ!'-l0!y55!'E5&6u!'EG2>HQ8N!y5'S>J!y8&S>K!y;,!'/F:!y/,Q2Tfofnfm!$BYGl!$BY/!}z%!zB$L!$BY+>LO!$BY3>MO1S>NQ1dQ!s1%OO!$BYE>!$CW&>OQ>N!$BY5>P!x|$!$BY1>P!$7,->Q!$BY+>QO1!tq$Q!th'O2S>R!$BY+>RO1Q1_!s-$!$BY%>P!$BY1>!&yk=!|k6NQ5Wfo!#9#An!#3p'S!$:a%O2Q!|l7o!|l=!{n7!'3l7!|j&S!|j/!tE-!|jCo!sz'S>T!s}0!'Fy2!#|:$>U!tL1!|k+>U!|kDo!|k+o!v?+V!|n?nO1Q>S!|n/!#71$o!#iL&!|w'!|3/1SfP!#6H$W!|<=!xG5OQ5Wfp!xG1!'G#,>V!tG'!x89p!x8-!'F<-8_Q!vv11Sf1Q!#5k$X!x#$V!x#/!t4-!si,`!x#8pO!#5k82Q!#5]$Y!x-2!&P6$>ZO1S>[!x10c!x1'Z!x19!'F<,p!x1+p!#5vEoO1Q>V!x-,!'F@&p!#<9$\!x19eQ1SfQ!x1%!'L0=Tfsfrfq!#5?Gp!#5?/p!~l'S>^!#5?,^!#5?5_O1S>`Q1dQ!s1%a!#5?G_!#5?&aQ>`!#5?6!$V@$!#5?2b!#5?/c!#5?,!,'L$!s-$!#5?+d!#5?,d!#5?%!$SE'Q>b!#5?2_!#5?;!{p1QQ5Wfr!{p13!#592q!xm&Q!'6E'!{|7r!{|/!'G?,!'G54!{9$!'6^:4!|?&e!zG'!$FH$!#3H$f!|N/fQ!'5A%!|N/n!t;8!$0S%O1S>g!t>25!|Q&h!|Q2!w`&i!#5Y1s!|N'i!|N9!'GB,s!|N+s!u7+j!|Q?rO1Q>f!|Q,!'GC&s!#5Y<yQ1SfT!|N%k!|N=!'G908{Q!u}7!w=$!ws$>j!w-/j!tR'!w-/!#Kc8t!xC:6!w'&m!w'2!$Jw$>nO1S>!'L4/!'G=%hQ>n!w-8!'G<-t!w-+t!#4VEsO1Q>j!w'+!'G@'t!#4V$p!w-8!'G:$U!w-%q!w-9Q2Tfwfvfu!#4TGtQ5]Q=!+l5$>r!#4H,r!#4H5sO1S>t!~|$!s1$u!#4HGs!#4H&uQ>t!#4H6!$NE$!#4H2v!#4H/w!#4H,w!#4H%wO!#4H,x!#4H,x!#4H%!'0O&2Q>v!#4H2s!#4H;!'H'-!'Gy4!yv$!'8d:8!z|&y!#3;+v!}&+z!{3/zQ!'7G%!{3-!'H?4!t;$!$QG%O1S>{!t>29!{6&|!{62!sY$S>}O1S>~!sZ/!'H8%hQ>}!{69!'H4,w!{6+w!u:'?0!{9?vO1Q>z!{9,!'H5&w!#3>;!'H%$X!{6$?1!{6;!u3+FQ!ux7FO2S?2Q1ZQ?0!w%-?0Q!'8I49!#Eg8!'8?::!v~%?3Q!'7~0!'Gn%hQ9j!ve9!'Gm,x!ve+x!~uFwO1Q?0!vb,!'Gq&x!~u$?4!ve9KQ1SfY!ve%5!ve7Q2Tf{fzfy!~sHx!#@I/!|T+S?6!#3#+?6!#3#4?7O1S?8Q1dQ!s1%9!#3#F?7!s|&?9Q?8!#3#5?:O!#3#5?:!#3#-?!$wc'dQ?;!#3#$?;O!#3#+?<!#3#+?<!#3#$?<!sG'Q?:!#3#1?7!#Nb<!w;%Q!ya8y!ya:<!zg&=!~y,z!|e+>!zv/>Q!'<-%!zv/S!t;8{!t;:=!zv$!~s2!sS$S??!sT1!'IV%hQ?!#]n8!'IR-{!{1+{!u1+@!{4?zO1Q?>!{4,!'IS&{!{4%A!{49\Q1Sf\!{4%B!{49!ub1!vw$C!~`$@!vh/@!t:'!vh/^!vh8|!vh:>!vh7!sS$S?D!vh2!#MJ%Q?D!vh9!'IS,|!vh+|!~sF{O1Q?@!ve,aQ!'>{0!vY,bQ1Sf]!vY%!'WQ5!%6s%@f~f}!~hH|!~h0|!|='S?F!~h-F!~h6GO1S?H!}D$!s1$I!~hHG!~h'IQ?H!~h7JO!~h7J!~h0K!~h-K!~h&!'/t&!~h$L!~h-L!~h&!'-7+?J!~h3G!~hB1Sf?!zC&M!~<,}!xG'!zO,!s?%~!|J+NQ!'BH+!z2-A!'4[$?O!zh7!$:D%!zk8A!zk6!sV+S?P!sW6!$CP$!zu%P!zu9o!zu+!$;h&!u>$!s3'!uA%Q!z~?~O1Q?N!z~,!'K_%!ti'!#>Z9qQ1Sf`!{2%R!{27!~C%Q!sp-!vf1B!vf$!vc;A!vc:B!vc:!sV$S?S!sW6!vc/S!vc9s!vc0A!vc/A!~`E!w2'?Q!vc,s!vc,A!vc=tQ1Sfa!vc%T!vc3!~m&Dp!&FF'!~sG!t@$!~v/!vl,!t5$U!~y-U!~y6VO1S?W!}U$!s1$X!~yHV!~y'XQ?W!~y7YO!~y7Y!~y0Z!~y-Z!~y&ZO!~y-[!~y-[!~y&[!sG'Q?Y!~y3V!~y=x!xP,B!#W_+p!'L4+!yY-D!~P&\!zk;C!zk:D!zk:!sV$S?]!sW16w!zd']!zd8!'QX%!zd'C!zd/C!~I+^!zgBCO1Q?^!zg+1S!$Ns$2!zn,D!zn={Q1Sfd!zn%_!zn5!t5-D!tl/D!|R+!tD,F!tD2E!#?[$`!tG88@Q1Sfe!tG%a!tG1!|5&Hp!'Oo'!|5KE!|53!%:K'S?b!|5-b!|56cO1S?d!zi$!s1$e!|5H!#`P&?eQ?d!|57f!|58f!|50g!|5-!+:P$!s-$!|5,!&5o,?!&5o%?!&5o'Q?f!|53c!|5=!x='F!x=/F!x=6H!x=2G!#\|<]Q1Sfh!x:%i!x:26!'6B$!t8'H!w@0S?jQ!'6S'Lp!'LL'!x^>!$>u-O2S?k!wk:!w4-!y2%I!y23I!v_'f0O2S?l!wK+!sC&f!%R5+?mO1S?n!x755\Q?m!x]/o!uT-!y1'n!z&2O2S?p!x@-p!x@&!#i&'Q?o!x/1Q?l!x@9pB012dQ!ve%5~!v;1!%4G$!s:2!xo+!uX&Q?kO3Q2Df!$3k&!#Cy$!%5,&f!#6C&K!sd1K!&{h$Q!%4tAp!$ly&S?qf4O!%4a@!sS&f4O2S?rO!%-3&?r!%4c8?s!t;&?q!sc,!t1&S?t!v`22!%L=4mQ5Wp+01!-;i$S?u!#s/,2!%L@%!#ih5!sY,O!'Iu&!':q$p+01P!%LLF!zgAO!zg3!'K6$?v!zj$6O2S?w!zj0OO1!s=%!#YM%S?yO1S?z!zm9y!zm/{!zm6z!zm6|!zm-|!zm&!#Kd'Q?{!zm3!,vu9!~r$!'^X-f3!u:&!-yb%!yd$?s!wt/!w]0>E!wD1!%9A&?vf6!xi+}!yw6?x!yf,x!%8h6?~!%Hf0?}!%65-?~!%8hAp!'N\&S@0f7O!%6wK!s^&f7O2S@1!tr+@1!%6g<!'Cu$p!'Q+'!#;c>!z$AQ!z$3Q!u8%2O1S@3!$pY$S@4!z'0QO1f!#[{'S@5O1S@6!z$8@5!z$-@7!z$5@6!z$5@8!z$,@8!z$%@8!z$+@!#[l?!w\8RO1!$ro$!wYOS!,eq%@9!wY,9!%;BNp!'9I&f<O2S@:!%;/,!s3$O2fCf9O!'e^0W!#MW6!su+!'9=%!#Ej3W!#Ej9!-cr$@;!sW6!#MW,@;!#Eq7!sM%xO2S@<!#E{/VO1f!%Xe$!#Eh%!t%0X!u8@W!u8:X!u8:!sV$S@=!sW1!'Wf%hQ@=!u1;X!#@J+!u-'WO1f>!u-,!|U&!te$Zp+01Y!|U]X!|U3X!zn'f?O!'X$0XO1f?!{S,>O1S@?!|L9>!|L/@!|L6?!|L6!%\E,@!%\E%@!%\E+@@!#YPDZ!x0@Y!x0:[!x0:!-CV$@B!sW6!zB/B!x7;[!x75ZO1f!$B{,!s|0\!tU:[!tU%C!tU4\!tU0C!tU;\!tU5[O1fB!tU'!yd&_p!&~g&]!yd]\!yd3!-;}'fC!yd2\O1f!%`<+@DO1S@E!yd9D!yd/F!yd6E!yd6G!yd-G!yd&G!yd,F!ydE^!wW:!'c-&!wT1_!wT/!sW1!%l_%!we9_!we5^O1fE!we,!t3-`!t3=_!t3?`!t35_O1fF!u>'!xp$cp!&JR&a!xp]`!xp3`!xp+G!xp2`O1fG!ww,HO1S@I!xp9H!xp/J!xp6I!xp6K!xp-K!xp&!#fZ'Q@J!xpEb!w5=a!w5?c!w55bO1fI!sN&6!'hI%!'dk-!vc0c!vc3!$5n'fJO2S@L!vf0cO1!s=%MO1S@NO2S@OO1S@PO1Q@OO!'h8%@Q!x-$!xX$gp+01fp+01e!xXJ!'h8$!wa5f0!w`/R!w`5!sa%!wd6!%ax,@!%ax%@!%ax+@R!#PB=!'iN'dQ!u`%T!#T7+!uQRf0O2S@U!z26!we-fKO1!wf0d!wf3!,cz$@VO1S@WO2fKO2S@X!wl0dO1!s=%!#9}$!'d|&!v[,Z!v[4!$xC,O2O1S@[!vY%\!vY-\!vY&!#6g'Q@Z!#Su?!vY%@M!vQQ!vAK@Xf0!uT8]!uT/!u?'^!u?-^!u?&!-G='Q@]!u?@5cQ@LQ@MO2Q1@g02=a!%4kp!v9$Q1BO5!v9$f0!u]'@Vfef]p+01bQ3aQ<JQ!xb$:fY!&B%/!,j?$S@_!s9$RQ!'g=8!,#p$@`O!&Fc+@!&Fc0f!%3z$@ap+01^Q@_f~!%3P&<NfL!'g62>J!vz%bO2!&Bw+N!tG5!zq&cO1S@!&Fy,1SfeQ!/oq%!sX-!xJ%Q@Y!zG%eO2S@fO1S@gO3ef6!sc/>HO2Q!sy4>=O2Q!sT$!uS'!#@E$c!#6B-S@h!vK4Q@`!#6e0!vD%Q3aQ1=Q@hO2!t/%6uO2S@if!ul,@iQ@h!uP3Y!#Ah+f!s~1!tg%NfKQ1N!sY,fQ>!#E%$f0!tK+dfUQ:j!x}&O1S@jQ;mfK!ta$!#ae,d!#ae0@kO!#c$$NfKQ@kO3S@leS@mQ@l!&GC/!y$&n!'a32!+|1%!%Jt3!$<>$@o!$m$0S@p!&Gu5h!&Gu5@q!&Gu;!+t&%!#dB,3S@r!%NI~!%NIq2!,pZ92!,pZ0@s!$qkA!%b4'44!%asV6LO4f9Q6K!,J>;9Q6H!,KK-!s=,IO4S@t!&tHga!%`B&`Q6RO3S@!'-P'@!/1B`6RQ4g!'R1+S@w!suD!,BW\!'26'!,37$!tA'xQ!-ESG!&rh~!&rhX7B!$zC+S@y!$zL{AS@z!$z:BRQ1Nf0Q1~f7f4O2O3Q=qQ50!,ef%;|!|X%!#_A${Q@{Q;|!#3{-!s+J!$yeZAS@|f!'RS,!,e`&!s5-1[!s0+!%PO<!%683fjfNp!#br%22!%64R!$yA$!%1t~!%1tui2w7heq_op!/8s$wO2O6Q@mQ@lg02>jS@}g02?US@~Q3qQ3rO1Q:b!/dE&!&pI'g02?oSA0Q22fLO2SA1O2g02@LSA2g02A1SA3Q1NQ@~Q:jQ1wg02AP!sw+!sk&!#<#&!#<|&!t7&QA1g02B2SA4Q1NQA!,{#&:b!zd$!{;$q!s}$NQ!tP%0!$m=%qSA5g02BWSA6fLfL!t/%fLO2O<SA7O<g02CDSA8!u,+9g02CfSA:Q2!%IM&L!#=E&QA1fL!#T9'wfL!#F[$!sB'Q22!#Zl$SA;!tV&MO2SA<Q1N!#=o/!#=?$A=!#=o2h!#=o9!/U@0!#:H$A>!#=l5j!#=l5A?!#=l;j!#=l5A!-^W~!-^Wr2C!#=l9D!#=l/AA!'3mV!%y$'40Q41O3SAB!%y$&!'ih:!,zZ'6CO3SAC!,cB$AD!,c@5!#>mHa!%yM,!-Gp3BO!/V3@6c!#?/5!'5B$SAE!#?/Eg02D@SAF!#=Oog!#=O,!-q/$AG!#=R&AH!#@JF!sV-IO7!tWXAGQ4R!%Vp,AJQ4^!'3%G!s|CaQ@!'5OJ!#AS[@x!,cb$AK!#@t~!#@ty4m!%<A~!%<A1!%<;N!#8A$6Z!#A3&f!#{q+wf9Q22O2f:O!#8?'f:Q1~!-]g%ALO3Q1xf6f9O2SAM!so$mf>O2!'K:%!-$R+!'4,+9!#7x0!#Ao~!#Ao'!-LE6rp+02E!#Ax%SA!#D'&NQ22O3SAOfl!sJ-!#B5$E!#B5RNfOfPp!'Fx%24!'mHYi2x!/F[%!y6%x!#@\,T!#A$,!#A:$!#AL$!#A^$!#Ap$!#B0$!%k\~!%k\8xi2y3z!/K2%yi2z3H!s3&z!%Ye%w!#BO$Q@}Q1x!#VQ%LO1O1SAP!%pE'A!%pP%A2!zs'x!#A6-!s4$Q1Ng02DdSAQQ;{O1i2{1y!sG${!sM&APQA1QA4!#A}+1N!t@$j!ss0!s1,A3!#Bu%:j!#f{$!s>%SAR!#B}+QA7O<SASQ1}Q1}!#CM&}O2O<QA9QA;Q!#A<$A=QA>QA?Q!#?M~!#?Mh!#>s&!%w%K!s%$!'Kq4!#>a'!+%BA!#>E=!s61=!s6':Q1Nf<O2SATf=!%|\0!sK+<5!sV,!s+%A!'br-SAU!sv2=O2SAV!sv/SAW!#?O8!td87U!tZ1!t,,@!s?2!'Mp3!sE-!s\,D!uQ3!#XMD!#@?Q!'d68?O6SAXQ!#?H?!s`9@O6SAYQ={!#?6g!/c`,!-c>%A!,|Z'A!,|Za!&<l3;u!#[V$A\Q4`O3SA]QAG!&&P$!'P%i`Q4RQA\!u8+^!#A9\!wE:AO6SA_O7SA`!t&Z!t#:BO6SAa!wxBZ!/f{0Ab!vO-!-AZ+!#A&~2ai2|5__x1!#7O$|i2}!s5$!#i%$}!s+$!#AN%i2~4__p!s@%~i304__p4pB0130!#5TVA:Q21f=!#Ax'<!#Ax%f>!#\@'!#?;$c!#A~$xf=f;!#VE%!&-=&7f8O2!-f^&!'Nb%f<!,xa$9O2SAd!#Bs&Q2!,y6$AefC!t5%EQ1xf?!'fs&!sH%>O2SAfQAfQ7jQ!'O8$1xf;!'Oy$Ag!#Ba[!#Bml!%XE$|!s+$}!#C#-!s+$~pB1130f!+@_0!0Qc$ANQ1wfl!#}n$Ah!#WV%lO2SAi!#C=0d!#CGO!'P4?fNfOfh!'h+$L!#CU$+026!#CZR!#^%$!#^k$!#CO~!#COo!s+$y!s+$!#CA3nQ@pQ@qQ!#o~~!#o~h@s!}i,!%{P2!%{@bwQ4RQ!-/+'!#7$+!#l>E!%e\$e!%{u$A!'`E'!#6$MSAk!#4>,w!+=6$0f1!~m,Q1~Q>5!%{i@SA!+2S+C!{}7p+01J!%{o~!%{o|!s+$!#K4-w!$H~2!#yl$AmQAPO2SAn!$JO$!sN%AmQA!sD$o!s<%!#KP+w!#J[/w!#8^&QQ2iO!-3'$!#KF%SApQAnQAog02EBSAqQ!#9@5h!#KQ9!s1/h!sS&3a!#Lb$E!s7&g02FK!&%R$0O2O4!#Kv%!tS%2SAr!u<$m!#Kj%AmO2!#M%&SOBQ28Q28!sB&28!#L-~!#L-~!#L-1!w%7!s%4!#cZ:ACQ=i!#L$+!sM5!'qB5O!+0NL7Q4AO4!-FU3<!#Jm+<!#KQ-sO4SAt!#c^5<!s6:AT!sg/O4SAu!#dc=!-IZ'?!tE1v!+2A$!sR06!#Ki+!sR0w!#Klv7^!#6AAu!#dH/!#K{<AX!soG!#dH,x!#dEi!#K-%w!+CC$Ay!#Jmf!+4~%w!#Kagb!tz$j!#L`'7!&bCK!#Ki;AY!sdE!+3Ff!/E:egQ!-NB'!srf!#Qj%l!$&u+Az!#>JI!wM'4u!wM2!#g]4!%|z~!s+$|!s+$!#gk&B012~!#6SP!#M#$<!#Ll%3f;!#M#&!#M:&3!#M#%{!#h#,<Q1~!0dL$SA|O3Q>1!#M7/3f4!#M/$f>O!'uA$21QAffBO2Q!#LW$Af!#J$%>O2SA}QA}!sg0:f;O2SA~f<O2f=!sn%!#Lo~!#LoO!#Li/f0QANQAhQ!#L=2!&:bE28fN!#L\,!#CK3!#h`'f_!#hbW!%~<-!#L-~!#L-~!#L-~!#L-~sQ7<Q7=f!$EY%!$1v$0p+020O!'X?~!'X?{!s+$wQ1!'T%,dO!'T%,@eO2e!#I+3!$In&!#Hy$B0!0w5$!sC41O2SB1!sC%!#I$<ApQB0QB1Q!#Ha^Ar!tG-!s0,!#l~%!$Kn+!#HA-1OQ1O!sI'OO2SB!#mL~!#mL~!#mL[!s%%!#mR2MQ!/d[+!sB5!#mw2~!$,C$B3O!#H^_?Q7UO4SB4f?!#G2+!s1+:Q1Nf>O2SB5f?!#Fs,B6!#lA0!#Gu2D!si2?O2SB7!si18!#m|E!sl'AV!sb/O4SB9!+='-!#Hz+!s+%@!/fK-!tY,!sq%T!'%j/B:!td1;!#IDvA_!#FVD!#IDHa!soG!#ID'O7O7SB<!#CgB!#mns=mQ4pO3SB=Q4SO3SB>!#H4'!#DX%\O2SB?!#EWgSQ4RQB=!#EO&B@!uCgcQAZO3SBA!u&$w!#J8c!#mz9CO6SBBO7SBC!t&Z!uC@!-~Q$!#sG+BD!tW;DO6O7SBE!#L+~!#L+&;!0Z^m`!#K8+BF!s}C!&J@-!|T@e!xd0!#KO6!#KS~!#KS/}i315__x1!#q]$1i32!s5$5!s5$!#^&$!#Kw0!#r+[!s%%!#L1$?!#Kb%1f>!#L1&@Q=}O2O2SBGQ1xf?f=!#r$1!+Xe$BHf=O2f@!#Kr%1wf>QA~!sQ'f4!s@$6!#r2-BO2fF!s7+1s!s7$H!#r/'AO2SBIQBIQAeQ!#LL'7o!#L5e!#LAx}pB1131!s+$2pB!#r><x!#q^-}!#r>$!#Lk5!#r&mQ1Of!#Bw%2EO1!#r70!s=%!#r<X!#GL$!#M4~!#M4~!#M4-!#Gu-dO1Q@jO!'y40@e!s:-OR!&D^+56Q1?Q1?Q!&5Y3gQ>8p+01!-c711!&LZ3!0GQ32YO1SB!,kY$B!,i{$!&Le&BL!&Le+BL!&Le+BMf0!&624!+>wWi!&|t$0Q1Q!$qg+M!05m$SBNO1O:!%#L/1!$lo6!sN$2O1SBO!%%0-84Q!s71!&L@02UO1SBP!&L@+BP!&L@$BQO2SBR!sc2!&MT&!%167!-l1%!$;n%M!v^$!$|?$!&K0T!s/%BQ!&E<&!-j4'gQ8;!&KK'!&KQ6eQ1Sfif1O2SBS!%OV/YO2!s$/i332m'pB0133O!&K^5!y~=h!%Cq%h!y~9!yH$O3SBT!y8&SBU!y;ej!y;7NO1f3O3SBV!y;66{O2SBW!y>3V!y>'!-a90IQ!s71!y>-!y6$O3SBYO2SBZ!sO2!&Bv&!y&8g!y&0N!y&C!&J}?!y&&!yE'!-iX+{Q8L!y&1SB[!y,&SB\!y00j!y0%]!y0?!y&1!$|t%i!x`$!#3e$!%&rG!%#?&fO1fMO2SB^!%/b75hQBN!$|}2B_!%'04B^!%'+4B`!$}8+B`O1Q1_!s-$!$}8%B!&;y<!{G@j!{G&!-d~%!z}gl!z}7PO1f5O3SBa!z}1!zs5a!zs'b!zs3!s70BZ!s72!z[@i!z[0P!z[1!yN2l!yN%c!yNG!vx>k!vx&k!#3A02Q!#33'!u4&J!w1]m!w17QO1f6O3SBd!#3032!'5K%!w81!&Bh%SBe!vn0aQ!s71!sf$!~w%f!sA2!&In&!wB8j!wB0Q!wB:1Sf4!w?%gQ1Sfm!s2%h!wKE!}k&m!z9$!w7%!}kPjO1fQO2SBi!}k<d!}k4j!}k6i!}k6k!}k-k!}k&k!}k,j!}k=!yh6m!yh&!&^o14!yh3!&F=%!yhXo!yh7SO1f8O3SBl!yh44!yh8!&Z>%SBm!yW24!-&i$BnQ!sA6!yr%o!sA7!%J'+!yy8l!yy0S!~=;yQ1Sfo!yp%p!yp?!wB5n!wB&n!wB15QBTf1!wB-!&F#%!wBW20!wB%1!wB0TO1f9O3SBq!wB45!wB8!-]u&B!&b80pQB!-jS4!w8%s!sA2!&KL&!w18m!w10T!w1:!&EH$pf1!/#>1!w-0!}p%21!ur$!z;%!}pPnO1fUO2SBt!}p;!vd+UO1f:O!%:j3Bu!}~6t!}~6v!}~-v!}~&!-Q^'QBu!}~<!y\1p!y\%20!y\17QBTf3!#8b-!+ck\8O<SBw!zC]3!zC%4!zC0WO1f<O3SBx!zC48!zC8!&>;%SBy!z228!~_&zQ!sA6!zM%{!sA7!~_A!,lp&!zT&W!zT;DQ1Sfs!zTC!wF`9O<SB|!wF]!22?%5!wF0XO1f=O3SB}!wF49!wF8!+H9%SB!&I=0<Q!s71!sf$!w<$C0!sA2!&Jt&!w581!w50X!w5;KQ1Sft!w5?!~a&5!#Xv'3!~aP22O1f!u5$1!~aDYO1f>!~a5C2!~a5C!%LT5C3!~a,C3!~a%C!%?X&2QC2!#=a<!yc];O<SC4!yc]7!yc%8!yc0[O1f@O3SC5!yc4<!yc7C!25H%SC6!yR2<!~'%C7Q!sA6!ym%8!sA7!~'B4!yt0[!yt;\Q1Sfw!ytA!vW[8!vW%9!vW0\O1fAO3SC9!vW4=!vW89!vW':!|h0TQ!s71!sf$!vM%;!sA2!&I7&!vF85!vF0\!vF;bQ1Sfx!vF=!}:&9!un$!yL%!}:P6O1f]O2SC<!}:D]O1fB!}:6=!}:6<!}:6>!}:->!}:&>!}:,=!}:=!xtX:!xt%;!xt0^O1fCO3!xq4@!xq7!s\+_O1fDO!%M3&C?!xS0iQ!s71!st$!y#%@!sA2!-hI&!y#88!y#0_!y#;qQ1Sf{!y#?!tW-A!uM@`O1fE!uM,A!u<2A!#3#%BQ!sA6!uW%C!sA2!&F=&!uW89!uW0`!uW;tQ1Sf|!uW;!{V&=p+02<p+02;!{VQ:O1faO2SCD!{VDaO1fF!{V6E!{V6D!{V6F!{V-F!{V&F!{V,E!%c~DC!#aR$CG!x0;bO1fGO!%d$+!wj/D!x,$!s`;cO1fH!xj,H!sc4!xO%IQ!sA1!&@<&!xO8<!xO0c!xO;{!%YG%@!xR=!tX-E!u=@dO1fI!u=,J!u=2E!u=&KQ!sA6!#:gA=!uD0d!#QM:@!uD&A!uD9!zn&Ap+02@p+02?!znQ>O1feO2SCL!znDeO1fJ!zn6M!zn6L!zn6N!zn-N!zn&N!zn,!/%'EG!wr@fO1fK!zk:H!wo&O!sc;gO!%D'$!sc9!x9B@!x90g!x9;]!%ah&!x9;!tB-I!u#&P!u#;hO1fM!u#:I!u#CA!u#0h!u#;f!u#&E!u#7!z8&Ep+02Dp+02C!z8QBO1fiO2SCQ!z8DiO1fN!z86!%nF5CQ!z86!%nB,C!%nB%C!%nB+CR!z8EK!wU&T!wU;j!0Dy$!wU8L!wUCD!wU0k!wU;z!,'C&!wU9!t@'!-oI&!t98E!t90l!#6B:2!,'h&!t95!xf&Ip+02Hp+02G!xfQFO1fmO2SCU!xfDmO1fR!xf6V!xf6U!xf6W!xf-W!xf&W!xf,V!xfEO!x%CG!vn0n!vn;E!vn&L!vn5g02FoSC!,}f$!yh-p!%t;02!&IR22!&IR+pO2!v~,IO1fpO2SC!zo$ZO3SC[O1!t+$!uL'R!#>6%!&Uq+P0!&J$$SC]O!%is&!&9\$iQCZ!-]f%!tb$!wH%^Q!,^>%!tv%CZ!,^_$!t/'Q!#DF3C!&U8%Q!u_5q!u_2J!u_3J!u_+q!u_/JO1fq!xW%_O3!uY2S!#E3%`Q!uH-:!uH'_!uH+q!uH'a!uH,qO1Q!sy$!uH'!-or0Ca!uA<r!uA2K!uA3!&#~'fr!uA/KO1fr!uA%b!uA4TQBYO2!u>/7!u>'b!u>+r!u>'c!u>,rO1Q!sv$!w`-S!#4w%d!uH0c!uH0!sx%sO1!tW2U!#Id4!$11%2M!&PY%!sm$!tt&2fsQ;mfs!%p>12!'Go0SCeO!$_A&sQCeO3SCfeQCf!%YJ-2!&Ld%!%YG/2N!s;$!%Uu4!2A12000!%YD42P!+?LI!sR&O2SCg!%YD0!%YA~!%YAri!vJ:!%[k/Q@zQ!%eQ0k!%eQ0kO!$:u&!s0$!%JBMp+01SfNp+02;p+02Z!%eT~!%eT~!%eTO!s+$w!%}8,!~,$!|T<L!0Fq$!}C6t!}C4V!#57%h!sp8N!}F8tQ;mft!}F3!+mj0SCi!}F+tQCiO3SCjeQCj!}F0N!}F7O!yz-!|:0!}79Q!}7N!&Ns$Ck!}7~!}7~!|w+!}76k!}7Al!}71l!}7+l!}7VT!}7%<p+02[!}7~!}7~!}7fU!#PT4!#:e-t!}78u!}74W!#<8%l!sp8O!}78uQ;mfu!}73N!}72m!}7+uQCmO3SCneQCn!}70O!}77P!}7/k!}7DR!}7N!/%J$Co!}7~!}7~!|w+!}76l!}7Am!}71m!}7+m!}7VU!}7%=p+02\!}7~!}7~!}7fV!|H&p!#:Y;u!|H'g02GK!&=Fs2R!#l&$S!#l&/v!#I31!&hr2!#E-%1O2fv!#I3-O!0zW$SCqO2O3O1QCqfWfKfGQ6s!|I&!&=?/Q!+K&7!st'PO1fwO2SCr!#3@'_f\Q@<f6Q6x!&=Y,xQB[!vE$2O6!#3X2O!#3X1s!#3X'vQCsO3SCteQCt!#3X/P!#3X6Q!#3X-o!#3XCS!#3XM!+qg0!#3U~!#3Uwl!#3U9m!uM0!$``F!%<b2!%y\&3{O3SCuQ!1YJ6Cv!$s9K:Q4?O4SCwf3Q4C!%y&7=jO4SCx!-FO0!+t^/=l!$pw$SCy!-Eyc!%8{'S!$n5$Cz!$g:&C{!$h[Cr!$h[`pQ4gQ4S!t?+|!$m:]^O7SC}!sgZ6kQ4zO7SC~!$l2~!$l2L!-Dx~!-Dx1!-1$+!$kc+SD0!$kp~!$kp%!+6;O!$jo$QALO3SD1Q1x!0FV%D2Q1xf7f:O2SD3!-,_-4!%\d$D4O2SD5!+6h%6mQ!-,?'!#3F%~!%7J%D6O2SD7Q1xQD6!%]m%!#6_-!s+V!%y0k!%\{,!,4$%!#AG&n!#AG0n!#AG'n!#AGUV!t2,!&<I$Rp+02>p+02]p+02_!+es~!+es~!+esTwOG!+-K=XQBM!2<42!'|^,2@QCrO!20#911Q!$h[1D8!$h[+D8!$h[+D9!$iZ91!$ic01Q5Q!sw/!t%/:!t%-:!t%-;!#k4/1!2>1+!'~2+x!u>+!#o3'86Q1Zp,2W!&pm1>>!s>91Sf1Q7!#YW%2@O1SD<!$fS+!+4~'!#BL&QO1fxO2SD=!'M-'!#B2$!#@q&!}k$Cr!'Aa%!sl-D=O!'88/!$bc3!$h^'>=Q8<!$h05?Q!/o94!tK'!+4KCYQBTfU!x~?D=!x~+!x]$O3SD>!s7':!s7&!,SJ-000!sx&!w[5!ss$!w[,J!wC/SD!'pN,>I!sA1A!s\-_QD<O3SD!0-r&!+%J+!wU'R!+RE$SDC!wU?!ws&!sl0DC!wUB!$g1'>HQ8MO3O3SDD!wX&SDE!w[-u!w[?!#uT%!s'$S!u%$!#uTG!v^$!#uC@x!#KE1!'-722!+1T'fxO2!sx$!#uq4D!&uM5D=!#uq4D!&uM,D!&uM%D!&uM+D!&uM=!zK6[QBTfW!zK?!xP+SO1fzO2SDHO2QD>Q!z@4W!z@;H!z@%!z'%!yn%!y`>TO1f{O2SDI!y`@H!y`6I!y`1!y2/?EO3SDJ!y57!v45\QBTfX!v411!}Y1I!u{:X!$_W-^!u{-I!}=0c!#5r9Y!#5r;2Q8DO2Q!#5j-d!vY3UO1f|O2SDK!vY@I!vY0!sl$DK!vY;eQ9|O3SDL!vY5!|`&Xp+02Wp+02V!|`IK!|`D|!|`2U!|`3U!|`+|O2!sx$!|`6!$4M5DK!|`6!$4M,DN!|`&!$4M+DM!$ZdI^QBTfZ!yL13!|Z9VO1f!%{R$!yZ7Z!$f34x!se0WO1f~O2SDO!yk0s!yk:h!s>98{!yd0u!yd3X!%p_$@O2SDP!yg@O!yg0!so$DP!yg;yQ?TO3SDQ!yg7!$dX'!|C%P!uV0~!uV:m!|C<6!|C4!+&A+!u]'Y!u]%AO2SDR!u]@P!u]/!so%DR!u]:!$cp$b!$+c$SDS!uc3!|J&!{D$!{8$Z!|JIR!|JC!uB%!|M1Y!|M3Y!{D'!up&!s~$!|P6T!|P6R!|P6U!|P-U!|P&!}Y+QDT!|P<!+%T%!{E1[!wX%CO2SDV!xp/9!#Di9>|!s>99F!xi0@!xi3\!t7%DO2SDW!xi@V!xi0!so$DW!xi;DQ?aO3SDX!xc5!{@+W!uN0I!u69?3!{@<:!{@5J!uU3]!uU%EO2SDY!uU@W!uU0!so$DY!uU;KQ1Sff!{@'Z!u[1!{>&`p+02_p+02^!{>IY!{>GE!{>2]!{>3]!{>/EO2!s~$!{>6[!{>6Y!{>6!'&f,D!'&f%D!'&f+D[!#BJ<!{81^!wP%F!xs+!x5'<!'3F&!xT9<!'9W&!sE;!xs3!sy%!'3a,!tP'_!tP%GO2SD]!xz@]!xz0!/y{/2`!sl%HO2SD^!y6;\QBSO3SD_!y03!t-%^!t-0a!t-0a!t-%IO2SD`!t-;bQB]O3SDa!t-/!z6&!sl$cp+02b!z6I`!z6GI!z62a!z63a!z6/IO2!s~$!z66b!z66`!z66c!z6-c!z6&!'80'QDb!z6=w!vk,b!&/7&2!w80m!w80c!sK%K!x~%!w57qQBhO3SDd!w50!-/:/!ss'!-E:%LO2SDe!-/J4!s:$1wQDe!u}/!wU0e!vU%!$Dl6e!t'%M!|R%!-/]4!sN'f!sN%NO2SDf!t?&!'h_-Q!'`c0!'R]$!sd+h!sd%!3cC&SDg!#B{0!'_P6qQBT!+a]%SDh!s=+F!#D&$f!#Ck8!+b5+!zw$mp+02lp+02!%,~;!0=i2!zh7R!zh2j!zh3j!zh/RO!#uc,j!up%RO2SDi!z|8!%-\5D!%-\5D!%-\,D!%-\%D!%-\+D!%-\9i344Hms4pB113!s+$!-&04!tz'g!tz%OO2SDl!xA+5M!wd/!wP0D>!w7-!'Wv%!s}+!'Wc+!s9-!0>I7I!#7U@I!#7U@I!#7U$1!'=^,1SDm!#7c-I!#7c7l!ue%TO2SD!'k51!'WM3=y!tN<J!tmAJ!#9D%!t_,=z!tX3m!tX%UO2SDo!tX6!{4%31p+030p+02!%'B6!{+DV!{+2n!{+3n!{+/V!{+/n!to%VO2SDp!{+8q!{+6p!{+6r!{+-r!{+&!0+v3!$P@-L!y3AM!wD><L!w=/:!#F#230!uL%XO2SDs!w=8!t7-N!xUAN!xU4!0BB+!t>'!/Fi%YO2SDt!t>4!xS&5p+034p+033!xSWZ!xS132!xS232!xS/Z!xS-32!tm%ZO2SDu!xS8v!xS6u!xS6w!xS-w!xS&w!xS?P!v{AQ!v{5N!v{34!u4%\O2!vx6!sr-R!-k@$Dx!su0R!su35!su%]!su4!wm&9p+038p+037!wmW^!wm26!wm36!wm/^!wm/6!th%^O2SDy!wm8z!wm6y!wm6{!wm-{!wm&{!wm?T!wN5X!vW38!tm%`!vW5!'T,?!v?3a!v?29!v?39!v?/a!v?/9!tP%aO2SD|!#Me$}!vB2!v?6|!s:-SD~O1SE0O2SE1O1SE2O1QE1!w1&SE3Q1!'U%%3=p+03<p+03;Q2]Q:i!'S22hQ1iQE1!$VW&!#:C-E4O1SE5O2SE6Q!'O}&!sx3!yp6!vH'E4!v]<b!v]2:!v]3:!v]/b!v]/:!v]%bO2SE7O2SE8O3SE9!y|3E!+NY/E!+NY&E!'qj-SE<!s,%=O3SE>!v\&?!z5%f0Q1_QE>!z/3!v]$!0>>,!wH%@!v?N!t0'!wC'=O1QE5!0>6AD~!wI]E;!'T+/!tJ/9O1SEA!tM$!uC$!s6$B!tV>!v\'!t\_QE<!t]6EAf0O2Q!tL:!y`+D}!|69D~O!'UH%HV!$?$s3=!$?$$~f0fWfOfrQ!'U8$!tX+f:f6!|a18!|a'!{V&O1SECO2SED!$-,&=Q!'sd$H!$`|/!$>z/C!$UL$EE!s9$R!'V'4!$A|%3;!t</c!t<%FO2SEGO2SEHO!$?B'SEI!'Sp-!sm2!|k,O2SEJO1SEKQEIg02I_SEL!u0$!s`%ZQEJ!sf8QECO2O2!$@1&=!#Pl%1ZO2SEM!$@H1!sW$!}G/!+Hp&N!tU$QENO3SEOeSEPQEOQ@}!sC%!uv8!up%!u/$QQEH!#8R%NQEQ!vM9A0Q22!s[&SERO2SESO2SETO3!&6W,R!$54$!&5o-!s9+Q!&Xc$1!%w2%0O3!&Xl0QEQQEQ!ui&EQO2QEHQET!&7:a!zW'P0!t$%!s1$O2QEGQES!&8>g!v=$!s0,!&8>,3;!|z$EFQER!'#\OR!zY,!sa&1!'CA>A5QA6p!'n;&c!u_&!xO&<O<OBSEUOBO<QA8!x4/VQ!'C1,!s<&!xu'R!s6%!'1|'!t$%22!sH-Q!'C:'EW!y6,dO2SE!3YS$!$Gf+3=!zo%Y!$Gi13!4I,'!$DW03!4H\%!#YF'000SEZ!$G{43@!'C=5E[!$G~:3@!s~2!sU$\!$H%~!$H%q3Y!vP:Z!uP/SE]!&^=\6CQ44!&^2<!'CQ5AD!&<c3!&<eM!&^-,!2xt/!&^W+@!&\T/E^!-=1$G!&;wA<Q4AO4SE_f<QAu!&]\7Av!&]G~!&]G@!&0b+!'BfX!&n,$!&:~'Q!&]De4w!$KG+6hQ4n!,U%'!s}an!/T?/!$J3Y!&5_C!3s;-!']m-QAX!&Zwe!t+-!/i{0E`!$Kke!tLE=m!t?+!05sCA!05sC!&8o-!&>AG>3O3SEb!07X,c!,q[,u!~Q$!&8q:!&]@~!&]@3!&]7\2!#;4+f2!#;1$!&]2/3Q1~f;f8O2O3Q1xf9!1|U$1QAff@O2Q!/Rd1<O2SEcQEc!#Bd'f9!&8L%h!3jw$:f<O2O!%-p-!s+S!&\js!$f[,3[!'FV&Ed!#>a'2CO2SEe!sH-!#Ep$!s0$!'FTO!ss$!#A^%[!,\Q&!&]-$2kp+03J!/S:^!&6v~!&6v~B212wO8SEfQEEf\!/>0$W!#LF%gfFQ8H!$cl+8HQDD!#B_$h!$gk,Eg!#Kt-EDO2O1SEiO3eQEA!%/#'!#N#%Q!#Uh$j!$hQ-WQ83O!$rb0i!#Pa+E9!#Pa8E<!t7%k!s,%l!'x['Q!#O'3BYO2SEm!#O-<!sG%nQ!#N='EKQEIQEfQEnf[O6QClfFQBY!v&,BY!v&&!v#-ClQ!um+!uX3BQO2Q!ts$f2Q!#MF$!#F--;!#F-$o!#F-2<!#B\9!#F^%p!#F12q!#F15>!#F16r!#F1;>!#F16s!#F1~!#F131!02{V!-3KPm!#8wDQ1NQAcQ!-2g&SEtQ7EQ;\!#5j4!#th,p+02f!-23,!&dQ-!&cs~!&csC!'k}&2@O2e!z@&EoQEqQErQ!xN~!xN7!#KYaW!{{:X!zx/!&i,'28!wc+f]O!&i%~!&i%~!&i%&!4kG$!#5@1wQ20!'pV'dSEuQ!#Z0+wQ20QEGO2!s1'S!&hiB20Q2!#Wd%Q2!#Wb+EUO<QEVQEWQ!#Sv$EYQEZQE[Q!#R/~!#R/h!#QU^!'0l-3~O!'0l:!&gD'CuQ4!&g?a<Q4?O4!#Q_+Qf<QAs!&fu9!'038!sv3DO4SEv!&f78!#Rv1!s+&A!-h}/Ew!'1R0!&f#uH!#P;F!&f#FJQ7^!'/ppSQ4nO3SEx!#QUl!$uN+E!-&=D;!#QzY@xQAXO7SE!#N_C!#Pdf!#P7D!&a^O>4!#O9+SE{!#OF~!#OFlQ<!/k/$Nf2!',X'Q1wf;Q22!+e2$!#OF'<!$t'$7O2SE|!#OI$8f;O2SE}Q1w!-Jy%E~!#OX%A!#OX-!#ON%!-m1%;f<O2SF0O!$t_~!$t_D!#OE8EdQAO!#N;%!#O'c!#N~+Q2!#N|0H!#O%W!#=2$!&^y~!&^y~!&^y12!#N;$!#KE,!s:%k!#>n51h!+Pv/SF!'$B$!#?#$!#>|/1hQEG!sQ02!'%2-ES!sB03!'%1EF2QF3!#oqb!#?z&!yE,!yN,aQ!#{Q,O2!'%-'B2!#@P~!#@P~!#@P+!'${e!2lS+!s%$7LO1SF4O1SF5O1SF6O2SF7!%4n3!s[$F5O2O3!sn0F4O2SF8!'%c+B!&Yg'!#A^7!t%+F8Q!'%wTB!#kl,?f7Q!'%CB!s6&?Q!'%%9B9!'$1+D!'#t/F9!#l07!'$3J!&~8D!#?dOwO3SF!'lEhw!-A=+AZQAG!#k:iw!#@c0F;!sud!#ix&;sO2SF<!t$+=!t$a!'%h36R!v~&>!'%h$F?!'%h'!tD+!tAaS!sr$>!u8+!'%]`!'%O%!+O-'FA!#BUC!'$pC!'#d~!'#d+!#m`~!#m`8!'c%&FB!vR2C!#mK2!s$1!'#F~!'#F+pB0131p!'#4yBG!#E?%?Q1~f<f3!#m_&4Q1~f>f!,A5%xf5f>O2Q1wf6f:O!'#>0=f7O2SFDf@!+wt$!'ra%fAQ1hf>f!5Ho$!#?6$7!sF$:!$aL'22fEO2SFEf!${n&wQ1sfE!+jH$!sH&DO2SFFQFF!s6&C!#Zw&fBO2SFGQFG!t^'hf?!tT$AO!sC$!#Fia!#G/~!#G/-!'#wR!#G;$}O2QEd!$/,$2C!#rz$Ee!#Gl3d!#GvG!'#{A!#^\+!#H,,fOfPfcp+02k!'N2$6p+02bp+03?!#H8$+03L!#H=R!#Fo$!'$8~!'$8~!'$84E!&<x-!'$7%!#HK,1hQEk!$f#%OO2eOM!&y?FYQD9p!,XP$!'$?L1Q!'$7$!%=T/FH!%=T+FH!%=T+FI!'$4j3?!&g'5Q2@O1SFJf2O3SFK!&F}0!2jm2QF!%|4%SFL!$T#11Q>9O2Q!s>1BR!s7%!&~|f8;O3SFMO!&xr+!&~t2!%951!&[D/p!&~cUZQD>p+01B!xJ9!ww$O3SFN!&~c&FO!wje@!wj4FJf3O3SFP!wb2!-@l1QF!1kE%SFQ!wJ/>XQ!s71BZ!s7%!&}Uf8LO3SFR!w[,SFS!w^&SFT!wa,!,qo1!wa>!$L8%?p+03>p+03=!$R9\d!$R91<!$R92!,x?'!$?B%!$R9+<!$FC$dO2SFUO!|&$V!$Up=1~QF!&4u/!$OI7FV!$H1/Q1_!s9$!$M{0f!&}pA\!zT&!0Ny$Q!z2gB!z275O3SFW!z2C!&7:%SFX!z23X!z23X!z2%FTQ!%:&/!xz8!uv>]!uv&E!}L12Q!}>+!tG&!&|n\3C!v/76O3SFY!v/2!2e?1QF!%1P%SFZ!#5w12!+zE$!s>1Bf!s7%!v6%!s:&gQ1Sf_f1O2SF[!|FC!|>&C!x6$p+03A!|>]h!|>2@!|>3@!|>/h!|>/@!|>%hO2SF\!|>%]!|>B\!|>E]!|>5!1y97!y=6_!y=&!0V<14!y=3!&|C]3E!y=78O3SF^!'/41n!y=3!,/j%SF_!|F0eQ!s71Bo!s7%!|F&Q!xz;!uv5`!uv&H!uv15QFN!&zwj3F!&zw3FJf9O3SF`!|52!2f21QF!'4P%SFa!uv0lQ!s71Bs!s7%!uv&S!uv9!{j&G!tb$!w_%!{j\l!{j2D!{j3D!{j/l!{j/D!{j%lO2SFb!{j%c!{jBb!{jEc!{j5c!{j6!xl1b!xl&J!xl17QFN!&z//!&yH]3I!&yH3FJf<O3SF!'3g1Bz!xl3!'3`&F!'34/>yQ!s71B{!s7%!xl&X!xl;1Q!&w@]3J!&w@3FJf=O3SFf!u>1!2bg2QF!31}&F!-K>/?2Q!s71C0!s7%!u>&Z!u>7!{&&Kp!#Nn&I!{&\20!{&2H!{&3H!{&-20!{&/H!$5'$0O2SFh!{&%i!{&Bh!{&Ei!{&5i!{&6!&ui]3M!&ui3FJf@O3SFj!x41C7!x43!%0a%SF!-Bs/?=Q!s71C8!s7%!x4&_!x49!u6[N!&tH3FJfAO3SF!'6[1!2_Y2QF!'6T&F!'5v/?CQ!s71C;!s7%!u6&a!u65!zB&O!t^$!vs%!zB\4!zB2L!zB3L!zB/4!zB/L!zB%4O2SFn!zB%o!zBBn!zBEo!zB5o!zB6!x+YP!&sX3FJ!&sT4!2[02!sQ,!&sI+Fp!wz/1Sf@!#Df%!s>0C@!s7%!x:&d!x:7!sR+B!tD;!&r@+Fq!tD2A!-9x$FrQ!sA1CC!s7%!#F/-!&qN$n!&i\>3Sp+03Rp+03Q!yj]8!yj2P!yj3P!yj/8!yj/P!yj%8O2SFs!yj%t!yjBs!yjEt!yj5t!yj7!vt'C!&i|<FJ!&qe=>F!s\=!&qa+Fu!wp0IQ!s7$!wp0{Q1Sfq!&i;EE!tB@!&pf+Fv!tB0KQ!s7$!tB/!-/q$r!&hV<3Wp+03Vp+03U!y2]<!y22T!y23T!y2/<!y2/T!y2%<O2SFw!y2%x!y2Bw!y2Ex!y25x!y2?G!w8@!&p+7!&oz9FJ!&ov/!wS0]Q1Sfu!&hT@!&nx9FJ!&nt/!s}0fQ1Sfv!&h@:3!wG$Zp+03Y!xP]@!xP2!,o>23X!xP/@!xP/!%d8$2@O2SFy!xP%z!xPBy!xPEz!xP5z!xP<!&n>9FJ!&n:/!vs0zQ1Sfy!vs6!%$k-!v0/[!v03[!v0/C!v0/!%`1$2CO2SF{O2SF|!%$D,2CO1O1O2SF}Q!%,2'_p+03^p+03]!x2]D!x22!,md23\!u$/D!u$/!%`z$2DO2SF~O2SG0O3SG1!x5B!%RD+O2SG!x8,SG!'=N&F1Q1_QG1!x$3pB!%2{0F|O1SG4!v/N!t1+1h!ws&G0!w+/!-@F$!u%/!%3=9!&h|1FJ!v~,!v{/CO1QF|O3SG5!v/=!-/y-SG6O2SG7!&i-0:C!&i#-9!u1'7!u1%FJO1SG8O2SG9!$`}%FJQ!sj$!&k:'!#M>/G9!{B&!u<>G1!u#9G!wp$:!&jv3O!#6&$!tu-6!tu':O1Q!tm%;!tm-:!&ji0N!#6j3G;!ttE!w2/!%cP13!%cP23!%cP-2E!{//!%fT$2EO2SG!%6;$!ws;G!';2/2SG=!v$4P!&mx33!v$'=!v$+>!v$-=!v$1O!sf%!v$/>!v$9!un%F!un2^!un3^!un/F!un/!%dr$2F!uA%?!z32!2d:0hf0!u2$O2O1SG@!uS+2!uS'?!|W/!12-$2SG!$hO/!tz$!t6$!uf-P!&\06GA!t;+!un;G!un2_!un3_!un/G!un/!%f8$2G!un%B!x14R!zK%!u\7B!u\/G!u\'C!u\0GO1Q!s|$!&wk/!#?23hQGC!u\DH!u\2!,x923`!u\/H!u\/!%h$$2H!u\%D!u\1Cd!uU8D!uU/H!uU'E!uU0HO1Q!su$!uU-R!zs41hQGE!uU5!t'+IO!&a:/!2f11!#7E%p+03b!-De%E5!sq'!u''!sm$Q;m!s-%!%;B1a!#>I/SG!wD$!%;B%2IQGFO3SGGeQGG!$lw/!0_,%!$lt0!54&%!$cw3!#^s$!$/q/!$ln5e!&TvL3!+mh$GH!$ln0!$gC~!$gCq4!%7H94!%7H/SGI!&aS34@!&G2/4!3#V'!s0%!&G2P2hfNp+03Pp+03o!&aS~!&aS~!&aS`C`!|a;!%rr$2I!|d0!}W3JO!'$A4!#4r5!s{+c!}^@J!}^&J!}^3!0jW1GJ!}^/JQGJO3SGKeQGK!}^0c!}^7d!z:-!|R0!}O9f!}ON!0bt$GL!}O~!}O~!}7+!}O6!-mR$G!6;1'!}O5A!}O1!1QO'!s0%!}ORi!}O%Qp+040!'$F~!'$F~!'$Fe!|Y?!%y]$2J!}V@K!}V1!&lo4!st'd!}O@K!}O&!,|823!0r<1G!%PK-2KQGNO3SGOeQG!%&$0d!}O7!4m`-!|R0!}O9g!}ON!,C/$GP!}O~!}O~!}7+!}O6A!#;x-!}L5B!}L1B!}L+B!}LV!,qB$3Rp+041!'$[~!'$[~!'$[e!#FD5!#;#-!}-%!}L6E5!}@,!%6N0!sh/!&&N$2MO2SGQ!'$`4!wj,;!5_2+!}M3!--_1GR!}M/LQGRO3SGSeQGS!}M0e!}M7!--\-!|P0!}M9h!}MN!3xv$GT!}M~!}M~!}5+!}M6B!}M01!%5AV!%4w,!2A>DQ1NQ2:!2A;1!%4`-!%4[+!0-Q%SGU!{J-!#F9~!#F9{h!#:k=!{O$!#Z8/!}A<!-[1$!#<X=!&4H$2NO2SGV!}HZe!}H2W!}H/MQGWO3SGXeQGX!}H0f!}H7g!}H/T!}HDi!}HNi!tl%Y!}H~!}H~!}0+!}H6C!}H0!{c~!{c~!{c-!-e8$!#[t5Q!{YJY!%G6$GZ!{\;!&7R$2OO2SG[!{\Z!11J1G\!{\/NQG\O3SG]eQG]!{\0g!{\7!-&k-!z_0!{\9j!{\N!4/M$G^!{\~!{\~!{D+!{\6D!{\~!{\~!{\;Em!{U3V!{U4g02J<!%yu_fU!0Hp$3gO1!t3$!&Q,-SG_!{F$!#do&!|5,!sK-fYfM!%x24G_O2O1SG!1ov3!}46!&FN$2P!#:a1SGaO1SGb!}>&_SG!%qP$=QG`O2SGdQGZf0!0]o'G`QGcQGd!~O%>FO2f!0^4-!$SV$:}O2SGe!tc3_!}''!%zW+Gf!sa/20!sa&gQ!s?2i!s?&h!s?23G!s?&i!s?3!sX%QGfp+03cQG!uz$B!39<&Gh!v&$!3952!-Ro$!y5$Ggp!39r$!sH1!'<^,Gefs!sE3!%U3-SfY!tR$f<!sL3FS!sL+!vW1!'>S9!y0'!x18SGj!vo,f^Q:_f<!'>d2!t?%SGk!'>g5!zR$!su/l!#6Q-OQGlO3SGmeSGnQGm!#6T/!#H<%!%V}3!'\W-!#5Z/000SG!-P{53k!%Vk5G!-P{;3!'S7/!#6Z$SG!-P{~!-P{r!#6E$!#6]5E!uP/SGs!'>|VCuQ;qO!,y~MCwf:Q<7!%t^5<!%/23!'>F,Gt!'>Fe!%-]'SGu!%,ae!2mI+G!';6C!'=OD!'=0D!taA!2}U$S!%+|I!%&J~!%&J+!,&SP!%u;\!2Jh$h!%&g$G!6_R'Gx!sdAGw!'>_;!%'-~!%'-%!2\N&Gy!'>_O1~f8f2O2O3SGz!/7U$;kO2SG{Q6n!,ut$;dO!%%i$!-8&%<O2SG|!0NL+!%Hj$2!'>_+QD6!sK%!-2:%G}!'>]~!'>]QSG~f!'>`/4!1vA+r!s5&!%qL$H0!s8-!#a`$FO!,OFH!#Vi'+02n!t5,!'>c$Op+045p+047p+04:!'>c~!'>c~!'>cUQ!#<x$GoQGpQGqQ!#;@~!#;@hGs!%45G!-5q=!s/%40Q!51]$!#:|I;!13Q+!13\+4E!13\/H1O!,gT<!sZ'!14~$?!%Dd/!5/v,Ew!sy12!%CtH!-IUE!3:<C!0aJD!39\g!-JDe!,cI,!37W2!0^q~!0^q%!%;MGxf4f!,ub$f8f:O2SH3Q7k!#85%3Q1hf;!%;[$!sB$!-c|$D4!1G@&m!'OO/;eQAg!#7Tc!#7Zf!0^s%f0Q!#730i!#7=4!0^t7!#Z&+!#7I31_!s`&p!$T$%43!#7>'8p+049!#7>=!#gg&!&%_E!#7H~!#7H~!#7H~!#7Ht!%UykF6O1SH5O2SH6!#7s+!5C=$!&BO8!%V/03qQH5O1SH7O2SH8!%V:'!%V_+!#8`'1Q7NO3SH9O!%Uld8!%UlIATO!,WoFB6O4f?Q!%Ui9!sZ/AV!,WH-!,XG0!#9?F!#MQg!%U3'7:!%U3K!%T^D!%S~gF?!tc$!%SbO!%S5D!%R`D!tiA!-c''!0Ou$H!3@E:!t&9!-ES[BDQAa!&CqgH!#T&'H!x6D!3/'~!3/'-!#P7'H!%^IC!%Unr!#RJ[FB!xb'FC!,V;<!#@{~!#@{/!%U}B!#87U!#RG,<!#RG$!/bs%~f>!s6$2!#As$!%Uh%5!1b4$!%Uh,<f6!,Uy%5!%UE%1wfAQFD!sN'f6fC!/\n%1wfB!,{<&1wQ22fFO2SH=fGO!%Uh,FO2fIO2QFE!s%&AeQFE!#_9$fDO2SH>QH>!#SX,hQ1hfAfB!%W9$SH!2rJ%H?fD!#S]e!s+M!%U|~!%U|%f!%Up+!#Cg$}O2!#D'1d!#D'J!%U^J!#TT%i!#TT33Vp!/t_%2ap+03Mp+03j!#DZ07p!0|]E!#D^A!%U}-!#D^~!#D^v!|}2!#B68sO2!#BG23!0Z>$!#B8-!#RqA<!3ES-SH@!#@R'6G!3Ey-O4SHA!/8Tf!%jV$w!-I2&:Q7cO3!%mSiYQ!-7'8!teC!5SY'!&U0'!-9p&!&U9$!s,%!#b_%!#7V[Q!#6B70Q!7>j&1f4O!#6I%wQ2!-Wo'!#4X&3Q1~!1_P$!#63$!#4P3!#3N=f0Q2!':5,!#rF$h!#OZ&!s0%_!#sX+3Z!}5+O!7:6$BOK!'n7=ZQFIfV!%=h0!'fj,GjQ1sO2!'sM?!s%$7t!%\k2O1SHB!%\m+HB!%\m+HC!sw71Q!5Kb/HD!sc-D!sc-!+tx01!u4&!${J$!1+D5~QGa!#zO,!$-t$!sK+>:QGbO!%W_2FMO!'r;2!%Vl:!y7$!'r;@[QFN!'jn=!#xe-i!#6{$QO2SH!'lj-SHG!wO/!vw$O3SH!8#G&!vK$O3SHI!'kFD!uH%E!#z0&!$#F5!tT,!$#F0HJ!vg&i!vg6GQ1ZQHJ!s<$!vl2R!vl&SHKQ!'k5/!vd2!$vC%lp+03kp+03j!$yL\Q!$i,1i!$i,2!%>k'!ua'HF!$}j,!$q46HG!$~36!vS-!$Ry+!,Q0%!sd/!vX1!un%!'q:<]QFNfY!yJHk!wt%S!t=2sO2QHHQ!y$4Y!y$W!t28O2SHL!uN&k!y$<L!y$'H!0z+,!%W&:!v#5^QFN!'j_21!v#9!'G8$2T!v#J!'jp/!0z:0!v#=!t28O2SHM!v#&l!v#6X!v#$M!v#5eQ!0JU1!%Ak/40p+03op+03n!{o]U!{o2m!{o3m!{o/UO!$qv,!'IO$2UO2SHN!|'B1~QH!&62/!|9>m!|9/U!|9;m!|96!%W62FN!2_8%!s:+3!y29!'Iy$2V!y2J\!%Zl4!wx%l!y2>o!t2%W!y24O!uH&o!y26e!y2$O!y25yQ1Sfc!%<E8!|7&!0tW0!tg<4!'JH$!#:D$!tg0!#ft&0!tg6!u`$HP!tg491Q!0Fu1!%Br,44!#J''2!zq]Y!zq141!zq241!zq/Y!zq-4!'Kk$2YO2SHQ!zqFQ!zqI41!zq/Y!zq:!tf,!zq-!0qb5!wl93!u1%[!wl4R!t+&!%=D5!0q}$HR!wl5DQ1Sfg!%BtB9F!t_>!'KZ$2\!t_4S!t_&4!t_5!0oL$HS!t_5KQ!0Fg1!%C3'!#mu$7p+046!yK]]!yK25!yK35!yK/]!yK/!'MD$2]O2SHT!yKFT!yKJ5!yK/]!yK;5!yK6!vR&Q!wd>!'M_$2^!wd2!s{&6!wa6!'=j3!sq'7!sq%_!sq2!x25\Q1Sfk!%Cp@?C!t5;!'Mr$2`!t5DbQ!,ox2!y?&<p+04;p+04:!y?]!'NZ14!'NZ24!'NZ-2!'NZ-4!'NZ$2aO2SHU!y?FU!y?J9!y?/a!y?;9!y?<!0fS%!w:6!'C8$2b!w:DqQ!,hu2g02KGSHVp+04?p+04>fAp+04=fjQ2]!w4K!%{v14!%{v24!%{v-2!%{v-4!%{v$2dO2SHWO2SHXO3SHY!w:BW!s7-SHZO2SH[O3SH\!wC;<!wC/d!#Q2$]!wF7!tx&SH^O2SH_!3JS34>!3JS$4=!#?y/p!%Ej$W!s@,SH`!#@>'A!#@>,dQH_O1SHa!#@#<!,|&$SHbp+03J!tQ&!su,p+03>!,fw$!t:+cQ!sT$2^!sT'c!sT-2EQBTp+02!&33$SHd!sT&=!sT'd!sT-1!&-=%!sT+e!sT%1C!sT'e!uO+nQFN!t}+fQHbff!%Fw&dQH[O1SHgQ1N!#CY1oQFNf!,ze1B!vA+f0!v8<SHh!s^&!$\5'=!t&&Hf!w47Hg!w+CO3e!tz$\O1SHig02L]SHj!{V&!yk%kO6!t3,HbO3eO6!s$'f9!,_u^AO<SHleQ!s&-SHmf^!%b'X4!&6e$SHnfjQ1Q!uJ$O:SHoeQ!s&'!s~E!sc+_O1O:!&[X%!|C$!#^R&=Q!0o:$!'o8$g02MhSHp!$XJ%2P0!}46=!0/t%Hq!}#5=!}#'rO3O!$aU'!$XJ,!#;`8!#3>+!~i0s!~#1SHtO1Q!$Sh0!tzEp+02eO2SHu!t}>v!t}-_Q!'Rv1Ht!t57Hs!#3k2wO3SHxQ!'Rr34<!$TS0HyO!$TS,dQHyO3SHzeSH{QHz!$TS-!to%SH|Q2oQGI!#8:$SH}!$T344!'K'6H~!$T3/G!8E12I0!$S|~!$S|r!'Jt94!'Jt0I1!#fy2!$vj2!#jy-!#h{?!&V-,!'?0'>!#hn$SI2O3Q7cO3!'?T0!sY$I2!#k-2!#i8k!{F%f!|L$!/5>$SI3!3j9&!s>$~QI3!#iR&!xU$!#hv>!{#%[!z]-p!&4f$i!s>&!{W$!29\/!#r;~!#r;w!vU$HtQHxO3eO8Q!,bW$DO2SI4f5O6QH]!%4=%dQ!}7%H|QH}QH~Q!|-~!|-jI1!%1[4!'AJ'I5!s8-!#48$!&q5R!x}$!%1^$kp+04J!%1^~!%1^~!%1^WSI6!$n&'I4!#9e3H^!#9+$SI7eQ!s&'!sT<<K!#DZ$I8!s\%e!%f?/H[!'mJ%SI9Q!#=20>FO2SI:!%Z|,SI;!sc1XO1QH]O2SI<!sc,I:!#K%0f0!t/&!0]p%!#=2,!#>R2!sa3QHq!sb&>!sb5!yU,!sf>uf0O2SI?!se/f1QE5!$x~/!}6~!}6|!$vD~!$vD~SI@!#5S$!{K-Fr!w~2I<!xf&!0\{%e!z,$YO1SIB!%Z?/dO1QHXO3SIC!st>B!st&D!st+!sO6I9!t:/\O1SI!%[S&!#I<&IF!t3;i!|s&G!sj'!za%!#L#$!#S?%s!0C+1SIH!$r%'fn!0g7$IIQ!$r%;!#E+-I!1=}/IK!#Dt+SIL!$s#/Z!$s#$ILfsQIIfQQ6xQ!$r2%9of0!$rT3!80a&!u_'!1:?$HZ!#3x$MeQIMe!sA1g!uh%HiQHk!s]3a!#3y/k!#O5$IN!#3q1;!'Mj-I!,[Y%!vE,O!sf-XO1SIPQIO!vY/;3O2SIQ!vY3h!3nt,!#HB&!vE,R!vE2!sk%SQ!s?12E!s?&T!s?23>!s?&U!s?3\!s?&V!s?24!sX%QIRp+045QIVp+03W!3qC&IU!xK$!51q2!0MF%IW!wZ$ITp+01d!sK3!$yX$SIX!sK%!uH$I!sK3!'Ro%IY!sK%QfQ!sH3!$yZ,1SfA!u>&Zf0!sO4!y<3IZ!w8/IP!|Y+k!}m&[g02O1SI\!}r7]!sn;[!}g1!sD2N!t4/!}g$^Q!t/%!}g+_!t$:1k!}g&`!}g11o!za&a!za39!za$!}v1b!s\-!zW$cQ!s:&!zW'9O2SId!zW3o!zO'!zM-e!zM3!sa$fQ!s?12E!s?&g!s?23>!s?&h!s?3\!s?&i!s?24!sX%QIep+044QIi!zM&!3vT$Ih!zM&!57T0!zM'j!y[%g!zM&!sK1!zM'!#3m$If!zM&!sK1!zM'l!sK%dfQ!sH3!zM4!u>$mf0!sO4!zM4mQ1ZQIc!y5&o!zC&ng02P;SIo!zC7p!sd3n!z90!s:%a!sx,!z/$qQ!ss%!z/+r!sl21o!z#&s!y}0r!y}&t!y}3?!y}6u!s\-!y}$vQ!s:&!y}'?O2SIw!y}3r!y}6x!y}3!sa$yQ!s?12E!s?&z!s?23>!s?&{!s?3\!s?&|!s?24!sX%QIxp+043QI|!y}&!3{Q$I{!y}&!5<g0!y}'}!y3%z!y}&!sK1!y}'~!sK%y!y}&!sK1!y}&J0!sK%wfQ!sH3!y}4?O2SJ1f0!sO4!y}3J1!y'$v!y'&r!y}%J2g02QGSJ3!y}6J4!sd2J!#58/!sx&t!sx,\O1SJ5Q!ss%!y}'J6!sl21r!y}%J7!y},!y3'EO2SJ8!y30!w_$@!5@$0J9!y13!s_$:Q!s?12E!s?&;!s?23>!s?&<!s?3\!s?&=!s?24!sX%QJ9p+042QJ=!y1&!4#V$J<!y1&!5A,0!y1&J>!wO$J;!y1&!sK1!y1&J?!sK%:!y1&!sK1!y1'@!sK%8fQ!sH3!y14!u>$Af0!sO4!y14A!uZ&?!w+&SJBeQ!s&/!wi/LO2SJC!wi8!5B~-JD!wi3!s_$EQ!s?12E!s?&F!s?23>!s?&G!s?3\!s?&H!s?24!sX%QJDp+041QJH!wi&!4&R$JG!wi&!5D'0!wi'I!vw%F!wi&!sK1!wi'J!sK%E!wi&!sK1!wi'K!sK%CfQ!sH3!wi4!u>$Lf0!sO4!wi4L!wi,!w+$SJMeQ!s&/6!#I;,21Q2:Q7D!$?%%dSJN!#PF~!#PF|yQ!%&f3!8F[$!#ZVK!%&T?3C!s{,!$T~$!s4$Jp+04Lp+04O!%&T~!%&T~!%&TV2!$\8&HZ!#gk$HZ!%0`%SJOeQJO!3|y,H!4Ht%Hg!4+`'!#Mj&!sJ,a!sJ&a!sJ+!zc%I9!/nc$RSSJPQ28f!#nU9!#z_+e!#~|:!#n\&JQQ1d!#}NDe!#}N1=!#}N2!#N8&2!#Qs%QIJO2SJRO3SJS!#}:=IKO2SJTO3SJUO1SJVO4!#[F/!}N%!ud$!#]#%JT!#]d&JWQJQf0!sX2!#]=$!sX%I=QJQQIK!sI1p!#]#&!sK&>QHr!sK4!#\h/!sO&?QHv!sO/!~y~!~y{!'hCP46!$w6;7JO3SJX!,\/6O!+:ZW!0>Y-JYO4f4!+9l$!+:H7Evf<QE^!$v>7E_!$urH!%DrE!+7q+w!$]0i!4w1$yO2SJZ!$rtO!'e$<7^O7SJ!/N6au!#sr+6h!#tM&cQJZ!$_zk!85k$h!$`nlJ!/n3J!'grf!/p5D!$sY~!$sY,!wa%FB!#xy$J!0@]&!saAJ\Q4g!$t<+!$t9:!'i?~!'i?,!$sjJ!$sa+:!$sa&w!6Va$Q21Q<@f>O2SJ]!sO&6Q1hf=!/of$!+8f%!%G=->!/oI-Af!/It%2!%G=,1hQF0f=O2SJ^!t%%!4<8%J_QJ^O2!%6q~!%6qQ!'iK%f0!#CV:!5GGN!#}:>fNp+04H!#Cc'M!#Cc%!2o%O!'iV8!#Cl~!#Clv!#>B$HsQHwQHZO4eQE5Q!#oN/!#>d%AQH^!sH&IBQIC!s@,D!s@,!s8&9!s8$gO4!#D5+IEQIF!sZ,GQI8QHaO4!#D3'!+%?$1Q!9tE&!$--&QJ!,@^$!$d/&!#AG't!sW&!{P&oQJTO1SJ`!{D&`!sh%f0O2SJa!se5c!t><S!t>9v!t>4RO1SJb!t>&bQ!t4/p+03l!sT,Ic!sL%Ic!t6&Iv!t1%eQJ2QJ4O6QInQIp!#GV-In!sZ&n!sZ&J2!sZ'!sJ,!#Gz%Ia!s~'t!s~+5QJ6O6QIqQIr!s~0s!sZ&s!s~'7!sZ'!vx2!9xp'3!uO,SJc!v/,Jcp+03k!t&-v!t&&v!4Gy&!uV+!sJ+J2!vP&2!sJ+!sf,t!sf&t!sf,!u>&!sf,7!sf&7!sJ+!t_&N!wh-!4H_%f!3St%0!4H]%!u;'!xD+PQJ!ws$j!s_2QIP!s`$QIP!4Ib'I[QI]!tY,!sP+[!sP&[!4J4:IN!sH&N!sr,^QI_!sr6`!sP&`!sP+!#M;'Eu!#J&/1wQ20QI=!zf1!#I|'!sE&>!{,2!$#`/!sI%?!sI+!#Ip~!#Ip~!#IpB!%fo4!s/%!3t1-!%S/O!#Ij5!%RN$SJef4Q7W!#IX:7Tf;Q7S!%@p=7P!3`72!#Ija!+Z]-4S!$~&-!#H&cg!%f'L!+0'D!0vzD!+YJ~!+YJ,4!0yeJ!#Gdr!%'NDI2!%',,!#Ff~!#Ff5!#F`IRQ!5fE$~f9!'j&,f:O2SJfQ1w!3L}$QJ]!,~'&YQ<@!35m%1wf:QJ^O2!#Ec~!#EcI!#E]=!#b5Ui!#FA+!$=r,!#EX%!%7i[!#b=~!#b=~12w!#E=3!#:'%AO2!#E7+!s:&DO!01m'I9!sF$!#D{%!s:&G!#b&1Q!%AX$0QJVO2!+0@-!sJ%!$4H%wQ1hQJW!#>`$!sJ3!#<Q'1hQI=QIK!sK6!#<Y-1hQI>!sM9!#<a21hQI?!sQ4!#kV~!#kVz!~Y2!$O\>!#73V!$OI'!0F62!#60I!%Ri$B!#;A&!s+%u!%Rx%w!#>&$!0G4/!$PDi!z;%f!$P3'!xa%3!$:n$f4f2O!3[X%f!9zD0!$PE?O!#nY+!$PH;+04?O!9L&$!~r~!~r~!~r61hQIA!#nA%O!~z21hQID!sB/!s:&9!#nN%!s:$!#Q72!sJ&G!#nN%OO2eOIi354Hfr!xX$35i362E!%Op$6!4ecC373E!y#%37!4e=C383HK!t4%8!t$E94Hms!sT%9!t%E:2R!sR%:!t$7!4f;$!w-$ri3;2D9pB213;i3<2D1!s2$<i3=3D13!s3$=!sE%!s?%!s8M!%9T%!'0l$!#}4$!$t2OG5!#pd=G6!$r~'SJ!6~Q'hQF}!sL0!7<G'!s-$!5Ux$G5O1SJhQ!5Uv%bp!'1,,O6Q1i!sH&i!$H1/!sH-!uNJ!te/J!,ZA-QJh!te2i3>4Hfr!0,}$>!s+$;!xTC!sL$<!4lbF3=!yHE?3HM!tM%?!zKE@3HK!sS%@!sSEA4Hms!sT%A!tVEB2m!sR%B!zx?!sR%C2R!sR%C!{LED2f2!zU$D!$RT2!&=%19!$gT0J!2|~&Np+01aQJjO3SJkeSJlQJk!&=%/!4fq$Jm!&=%2!,7J$!'#24!/;V%!#F--SJn!&=85=!$h'5Jo!$h'/!+mn/!sF$p!$h'~!$h'q3V!vA:W!vA/SJq!&Lc~!&Lc~2O6QE0Q;pQD~Q!yP%JmQJnQJoQ!wp~!wpjJq!&AAVJX!#YP+!%si$!#YE:!&@[D!%q[D!&?YD!%p~D!&?{f!%lZf!%l,f!&?Qf!&>nH!5t63!#W2~!#W2/!%k[NGzQG{QJfQ7kQ!-Us+!#Vn,!#u~/~!+`0%Jr!#v+$!#jE%Js!5t'b!s+/!&>Lg!$:a0!'SE$Q!,0o'X!&y$/!s5$!#;+$X!#WaT2@!t2,fNf`p+02hp!'wY&I!&-'~!&-'~!&-'_O2!#D='!,Yh$p+03!%;qEE1O3SJt!%5x-E6QE@!#F+5JtO1!#F%%!s_&!#Ez$!s>%2!s>1!tYJE!/if,E!/if%E!%Fl&!tM-!,hc$E1O2Q!5to$E1!#:\~!#:\E1!,,>x!#eEC!8A@1yO1!#jXK!&xI,!5l3&!&xMDEtQ1xf1Q3GO2Q>!2p['!$'p%!~0$xf3!#4<>!,-c4e!}@+!&y8-!tO%!}4%!$DO~!$DOF!,-p&!$Bj-!-#`,!5fT8E!#y:%E2!5fT/3E3C!#9T$3Ei3F3C!#TG%F!4Yb1!#KJ5G2C!s_%G!#LLDH2C!#KJ$H!sR?!5fO63!$AZ$[i3I3Hw2!s9$I!4Z{&Dl!u{0RQ26QDg!-&8<?!-&84!$p>&2!%b&$1SO2SJu!-&F,!s3$O2g02S_!%?W$!-}zn!033%p!+K--p!4ak%!$GN,2l!$GN12!3f>'!sT%2QDnO!-}o$!%9r-ip!-&q/!sM$fIfAfd!-~5%o!-~5,ft!'V0%!,f3?!-&6,!$Io$!9'K+NQ!-+h$HO2f8Q8HQ!,AE$!5b{%!#PP02!4y\1Jw!#PP-TQJwO3SJxeSJyQJx!-~B/m!sW%z!-~E2n!#M582o!#PP6{!#PP50!#PP6|!&fb;0!s~2!sU$}!#P_~!#P_rI!#P_9J!#P_0~!&1GJ!#LJ=!1apR7Tf3!#~T&!#~u2!8\K2<!4`j17Q!:Po/!sC'AU!#~fT!-~'fC!#<G`;hQ4RQ!0nWK!1vOE!,^l<!6F8-!-{3-!#{q~!#{q%B012^SK!+g8L!$C\%=sO3QD2QE!+}l$~!13b%!13Z+?!s0$fAQ1xf5!1YN&!$CB$<@!&c\2JrO2SK1Q1xQJr!&cUh!~{'!#|Oe!#L;$SK2!#L>1K!#L>0K!%;c&K3!s8-!#LA$KO!%;cG!&6B-p!0:r$!t8'!$`6$op+02[fOp+03:!#Gu$!$CJ~!$CJ~!$CJVyQJxQJzQJ{QJ|QJ}!#8>/!#8P$!#8D~!#8DJ!4Cz'!#7jL!s%2!&ReD7O1O2!&R_'H6Q7K!&SL;H!,&-,!8o59!$8MK@QATO4f@!s='D!s1,:Q1Nf@O2f@!#8>0!&S@<Af@QAVO!&S;D!$9'&B7!t'1!1+%>?!,D`-!tt,!sn%5!#:3-!u#3!$:#g!/9q'!#OF`wQ4g!0}N+!#;;~1N!&UA+4wO3SK4!#;IO!$$sEB>!t$$!s}P!1'Lg7:QAZO!1,M,2UO2SK5!uQg!&U6$!6[~L!,GB<a!sd\BDQBB!sdE!&T}~!&T}+!1'\b!$/v&K5O3Q!8nh-!s}D!,L%C!'$s~!'$s,Eb!u$+!sS?EbQ!8q?HO!#DA~!#DA0!&U{5i3J5__x1!$'<$JpB!&V2a!$As/=f9!$As&3f?!#\&$;f!6GV&~fAf5!&UU'Q1hQ1~Q7ofA!1+h$!&V/&BQ1hf=f>O2!sN'f7fD!,,6+Cf8!&V5-G!1,+%!#ZJ%s!s7$JO2QH=!s%&FFQ1xQ1hf>!1xo$!'&J%!1y,$Q!&V@3!tO%C!&V/$SK6!sT%K6!8rit!s+G!&VG}3JpB!&VM7!#F`$}O2Q!#F|0d!#G-4!&sR@!&VV6Q1O!#G=2i!st&p,2P0!#GB31fp+02Rp+02op!-QS&!#GV&!4T-e!#F#$!#Gk-U!#FE,!#m+~!#m+dJ!&J{=JQD;fq!%vo0!&DW,Do!%u|%CQ!&MO3q!&;',!&MO3p,!-|@4:QJv!&IT3!,&X'FM!,%v3?Q1SfL!&:b:!$E7%!&MS@KQD?!4652!uV/p!%xT<r!uV:8E!uV/SK!&7G,>G!#`X7!-aw+!%K^$!uy9FQFRO3SK8!u|&SK9Q!4Q%/!&L]81p!-dF>Dq!tC&!&JH:MQD?ft!v?=s!v?=t!v?4!v&E!-bU,!v&,K9!x`,9!xZ:!u05NQD?fu!u01!&IQ,Dt!u0=u!u0-!&I23!zy7X!uB8!-cY+!uB7eQ!4Fj1!+cY0!-cq@Dv!w~-!un1PQD?fw!un1!&F51d!s}$!tl%[O!&F#=w!v#/!&F#2!v#7e!v#8!-b]+!v#7yQ!8K~1!&E[>!tC7!/uk7!-c',!tC691Q!4<U1!+a1-!-cF@Dz!wB-!&B^3!to7y!to8!-aC+!to7DQ9!1'>5!t;-F!t;9?2!t;8!-a-+!t;7KQ!43C1!+^%+!-YW@E:!v&-!ss&Q!tg:!-UK8!,3}+!tg7\!,;%5!sy-C!sy8!%da$1e!sy9b!&_S3!u`&Ap+03@p+03?!$%JA!#rz$f!#rz03>!&RY2>!#rz-fO!&RY,>!tp%f!tp$!&=}2!vp4!&<n4!u]$?!sk%g!u]9q!&XT3QHVp+03Dp+03Cf!ud$Bp!3l;&!uU5i!uU2!3uH23A!uU/i!uU/A!th%iO2SK:O2SK;O3SK<!u^2SK=!&;'33C!&;'$3!,?h0p!//$$W!s@,SK>!&6u61dQK=O1SK?!#5';!ui%!sj%@p+02O!tT&!sx,p+02C!&;-$!t=+AQ!sT$1c!sT'A!sT-1J!&;-$!t#+B!sT&B!sT'B!t|+^QD?!sQ/CQK@f!7m7$N!u6$;O1SKDQ!&:[3_!s_&!,2>1BQHh!s=,!#xS%!&:=+KC!vF7KD!v>FO!&:@$K<O1SKEQ!&:;$!y3,!xD%F!&:B'!u@$!&:B,QHmfy!+tLYD!&9G$K!3st%1Q!tT$O:SKHeQ!s&'!t%E!sf/=!&9M+=!#4P+Q1!&7I=!zh&3SKIO1SKJ!#|P&!&6s1!sY$QKI!&6L43A!#|L0KK!#|L-iQKKO3SKLeSKMQKL!$Mv/B!sW%N!$Mv2!'p=93D!#|L5KO!#|L5E!#|L5KP!#|L;E!#|L5KQ!#|L~!#|Lr^!vP:_!#|L/KRQ1!$6m@!$64B!&6Z-Y!&6OI!#XJ+0!$l#$22!&5c+f!{v%!5R5%!&5%~!&5%~Q1N!|/'!&5'$!&4y%!#:F$I4QKJO3SKSeQ!s&'!s@+!&-U5!#8+$T!&-U6K!-nE/iO1O1SKUO2SKVQ!&-C&!},%1!&+j;!#<H$B!&Dd%K!406$!#6Q&1QKU!&6}$1iQ!}h%KNQKOQKPQ!{y~!{yjKR!$+mY!%+c-!'+nM!#qe/!$+r%!$+1&<5f;Q=x!#rD5=vf;!5ff$!$,F5X!#qBH!3>7D!'X^E!#o|H!73~%!2bpK!$+D[BDQ7^!t--@y!#g#~!#g#/!#fXR!#4}%ALO3QAM!#f4%;f!$rU%QJ]Q2!#e=&!1l<%!0$L+!7FO$4~!#:e-!s+V!$'lm!#cY-`!#cY%SKX!$'l+`!$'l'Y!s8-!sW-[!s0+!$'vTH!%%j$0f!su$Op+03Q!-Zf^!$Q$~!$Q$wSKZO!&7J;!#7T$AO1Q!#86$!&+h%SK\eQK\!&7X8K!4z[%eQ1i!#FY%]!-Zc/!#FY+^!tH;i!#9}%_!sq'!#9}$KDQ!&7D-^!0Aq>3B!#M:$jO2SK!3Xw,fNfIO1!&6d7K!+mB$!%o2+!&6,$K!7R?$KaeQKa!&6d0KD!tm%KEQKF!s]3?!#<0/k!#K>%b!&5|/^!&2+$KcQ1!&5|<!#F%$!u9,SKd!sh+!#M2$!sk%eQ!s?12C!s?&f!s?3a!s?&g!s?23!sX%QK!v`$:QKgp+02\!&5c&Kf!vp$Q;3Q!&5P%Kefh!s5$!&5:$KcfM!s5$!&4|%!&4S5!w'4!&2a2p!#RX,3SKheQKh!&3q8Kb!z$+k!z$&iQ!&4z,!z$-j!t=<!z$&k!z$11o!wu&l!&3B/^!&/T$Km!wu3o!wm'!wk-n!wk3!sa$oQ!s?12C!s?&p!s?3a!s?&q!s?23!sX%QKnp+039QKq!wk&!&3%$Kp!wk&9Q!&2n%Kofh!s5$!&2X$KmfM!s5$!&2B%!&1q5!wk5m!u],!4O2%SKreQKr!&1A0Kl!wW&o!wW&sQ!&26,!wW-t!t%4!wO&u!wM0r!wM&!&0j0^!&+|$K!&0j7!wM3x!wM3!sa$yQ!s?12C!s?&z!s?3a!s?&{!s?23!sX%QKxp+038QK{!wM&!&0Q$Kz!wM&?Q!&0>%Kyfh!s5$!&0$$KwfMQ;?Q!&/j%!&/A6!wM4!&,m&!wM0|eQK|!&-i0K!&/c+!wM%}Q!&/^,!wM-~!t%4!wM%L0O!&-p0^!&'+$L!#T~0!u~$E!&-p0L2!s\&<gQ!s2+!w&+!sk$3!s?3a!s?&4!s?23!sX%QL2p+037QL4!w&&!&-J$L3!w&&EQ!&-7%<gfh!s5$!&,y$L1fM!s5$!&,c%!&,:5!w&5!&,:%3D!&,:&L5eQ!s&/!v3/LO2SL6!v38!&,:-L7!v3'oQ!s2+!v3+!sk$8!s?3a!s?&9!s?23!sX%QL7p+036QL9!v3&!&+l$L8!v3&LQ!&+Y%<!~^$LQ!&+C%L6fM!s5$!&+,%!&'\5!v35L!v3,!&'\$L:eQ!s&/6!#=8&JN!#Ny~!#NyzQK0Q!$JM3!6li$!#EM0!#EC_!s~,!-yF$Dp!#ERb!$J;~!$J;~!&'M/K:!$15%:!&'M&L;eQL;!%_e,KD!sI&D!&'%'!#BS&!sJ,!$4;$QK?!&'M1KVQ!&#:&f!#bT'!&&e+!#5k$j!#kU1B!#kU2B!#kU-jO2QK`O2SL<O3SL=O1SL>!&$_1!#h2$!&&%-L!'$;-1!9\a$2SL?!tb'!&&:2p!#YD&!sk%KW!u3+K`!sP+!||~!|||!#R''!#aF2!3#ya!$[J$!2I&5!%xM\Y!$>WG!#bx%YQ;!6>t&!%$V-!#V?L!v8,!#U,$0f1O2f2!$;R,!#rC$!$<I$22Q;kO!5}\D!1Yc$!#4,-d!3$a~!3$a~!%ry,!#QW-!#@e$!#uS'QK:O4eQKUQKZ!%r9'K[!sE0SL@eQL@!%ry&KV!sD,D!sc$!#3f%K]QK^!sk,_QKTQK?!%r~+K!<gz$!%qf5L!1NT%O!%S|0K!%qf3L<O1SLA!#4m$LA!%qf31!sT/!uh&!sS%!s5+!#k@/!4s@&2SLBeQLB!#6G-l!#5{%l!sX&K!%rN'K}QK~O6QKsQKt!#6W/u!sZ&u!sZ&L0!sZ'!uH+!%q#$0!tw-r!tw1!s5'!%p%%SLCeQLC!th/!%qX%K!%qX+!t`'!sJ+L0!vB&0!%pp1Kb!%p<$2o!sS'!7;-/!tV'w!s5,!%o+%SLDeQLD!%p#3Kb!sV%Kb!%oU'KiQKj!%p#4Kk!sP&k!%p#1KV!%p#'!#7o'1wQ20QK!;sF&d!#i]~!#i]~!#i]F!s%%!$oR:3{!-`M8!$]nK=Q4D!3PB06Q!3Q5$!/MCF=QB:!$\|:!t/,!s6$JY!3PfT!$\]E!-x[KE!:F5`!$[[$!+0<K!%ouD!-x[D!+-n=!3%\-!-w:-!$S,~!$S,2!$RjY!$Ra%E|O3!$pT+=!$pT'!-vh$1wQ22!-Vf&SLEQ!#kR'!-XP%QAe!s%$f!%mp+;Q7o!$pM~!$pMQ!3J|5f0QKXQ!#kGw!#=Z%`!%n@,!#M$%Mp!#M,[!#?i$!#@k~!#@k|!#@C&!#8y%[O2SLFeQLF!%n$&KVO2e!#?}'!s:&_!#L]2!$YK$0QL>O!%lh5K!-wo+QL?f!%n$6!#:R-1hQKWQK`!sM1!#K@~!#K@~!s%'!#KC2!#8=$!+&$$;!#82b!$-%'!$j]%!%}R5!$i|EeQAy!sf2!#6$T!uk0!y-&!%lZ&!xL&>5QA|!%m,$!#3R@f!%l`+!,`/'!}y,p+03D!'=y~!'=y~!}431hQK[!#WC%OO2SLGeQLG!%l:&KV!#W;%O!#W3-!}L-1hQK_!#W;%!%l:$pB013!%=6$6!%dXG7!sLH8!sLH9!%f@G!%khC!s+$!%>v5p!%>o'!6a7;p+01Cf?O!7Zs/i3K4Hfr!2oH$Ki3L3C!7W-$3L!%euDM3C!7W-$3M!sSEN3HK!t5%N!vOH4!syEO2R!sx%O!%fqDP2B!%o?$Pi3Q3B!%o3%Qi3R3B2!%g3$!zr$3!{8$3!{2$3R!$Li$2Lp+02Kp+02!51`>!#<\+C!0XJ;C[!$I\2LH!%Cc-!1iw%!0W`5LI!%Ne+L!6P9$!s-$!sG%QLH!0HR8SLJeQLJei3S4Hfr3!vN$Si3T2B!$n]$T!zWHP!wzHQ!sLHR!%GoDU3HM!ty%U!sSEV3HK!sS%V!sSEW4Hms!sT%W!yxEX2m!sR%X!yx?!sR%Y2R!sR%Y!zLEZ2f!%vY$ZQ@NQ;pQ@!$GA21!,Y61L!$GA'fJQLKO3SLLeSLMQL!$G>/!4[%%L!$G>21!;Gs6p!2kg+!#FF-SL!$G>51!;Gv6L!$G>0@!1P`1SL!$G/~!$G/r2!,Y?92!,Y?/SL!#T/H!1C[,!1BED!%B]~!%B]+!%iHO;!$</~!$</&!#OoND1QD2Q!1=;$!1=#7!1<k'!%elg!%efu!4\o$SLS!#_w'2!,_k&SLT!s8-!%PH$!,_nRfi!t5,fNfep!1<p&1p+023!&yX~!&yX~!&yXUO2!8Yz'!4oI$p+01d!#=PG@TO!1$XBJ!4va%SLU!#=b3!2$[5@T!#=b5!2$[,L!2$[%L!2$[+L!2$[9eQ1dQLUO1!$\Z'!t[+!ug\1dQ@QO1SLX!uo8@Q!uU/Y!uU5LX!uU6Z!uU-Z!uU&!5XU'QL!5X41!uU,!tK%@O!%h1'@OQ!#;%$LNQLOQLPQ!#9I~!#9IhL!#exN!&x};M!/H6+{!+qg>7JQ6!4Q'[Au!/bE,<5!3kP+U!/`|2!#fK1At!&yF&!48%3!s_-f<Q!3k%J!4h[a!%k\$!%C<K!$R>bb!uz$]!$R>U!45[C!&z7E!/c}9XQ!441/!8Zu&!#f^~!#f^3!#fXU!$Rm%=s!%:2$1f;O!%X4'hQ1~QAdf<!#X{$f6O2Q1wf=QBHO2QLEQ21fCQ1xf@!%X?'eQAe!%X?/G|Q1xf<!%}Bn!#>`f!/^l8LSQ!#>H0d!#>RO!42'@i!#>T'f\p+!8Sn$!#>[Y!#f_~!#f_~!%sd3fJO2Q1xfJ!%sV9@P!#J1$@P!%sV-!{L$!80}$!8ZwD3[2A!%sH$[!#R}F!8Zp>!u8$ii3\3Hk!#WZ$\!s9$!8/7,3\!t_?!7Oe'!87o3!uk$dp!5W@$!#bx$RQ26Q?t!5WB;!8Y+$!5WB+!5O{+@!5_i&!26&$L[!%so,!s3$O2Q!8[2$Tp+01S!9p1$!s'%Q2]Q@4Q@2!8Zu4S!8Zu%!<ou1p!5]m%!s=2R!to&!s=%f^f2O6fJ!+24^RO<SL\eQL\!|U$O!$wcX1T!$wc$L!uB&!5_-$QO!8ZrI!s],Q@4!s[%!53W%!w{&!s1$Q@3!'R_%<JQ<K!sQ$!s:%fF!$DC%Dx!$SQ'WBQ@!#Bc$3SL^eQL^!$GM,p!2DO$L!54B@!6\<&!$GY'`!$Fs-1S!25?$L`p+01KQL_fkQ!54?%C\f9Q6{Q!54+/!2Ee/!t1&!1S:&!'U/'!sK3!u\$SL!2Bq%ef:!8[4-!0pt$dp!:+3+e!sA2!se&b!$MR1p!$Yd$L!$['?!uv5!$['0S!$Z8$L!tN$JQLcfkQ!8[7+R!t1&ef9!$Z<,!tl%Le!t;5!v$4!sK3!uA&f!sL'!uC/9O2SLg!uC3o!u;'!u9-h!u939O2QLhp+01IQLgfkQ!8[4+R!t#&if9!$Wb,!tl&i!t1,!wB2!sA'!u#&j!t}5?O2SLk!t}3r!t}6l!t}3?O2QLlp+01HQLkfkQ!8[1+R!t#&mf9!$U:,!tb&m!t1,!t}3!sA&!t}&n!t}5EO2SLo!t}/;H!tq,p!tq3EO2QLpp+01GQLofkQ!8Zv+R!ss&qf9!$S%,!tV&q!si&T!sK&rO3SLseQLs!t]1LO2SLt!t]0O!t],u!t]3LO2QLup+01FQLtfkQ!8Zf+R!ss&vf9!$QS,!t]&v!t],!sK$wO3SLxeQLxe!#c^2Q!#c^1!+;G'f8QLyO3SLzeSL{QL!+;D/!:6F%L|!#c^2!8qf'!#c^1!-r;$!#c^1!+;s51U!#c^6!+;s0;!-3M1SM!+;s~!+;sr1!&+_91!&+_/SM1!79]020!%@a'pB!$Q[~!$Q[~!$Q[+!#8H+!$@^$!s5'!$Pz'!$@3+!'67%Lb!sB+!zM%L|QL}QL~Q!xm~!xmjM1QAkQ!4LK,0!#JE6fv!$Je~!$Je~!%/b$!#n3$2O2SM2eQM2!8\$+@!x_12!8\$,@!xP&!s:$ft!#Pv&!#?H&!y?1!&lk,La!y0&OO2ep+01!1~D-o!ys1!s5'!|}0!#=K$!z&2j!z&&j!$Hi&n!sJ&p+01@!$H]1!t0-!s5'!':H4L!'=4%Ln!sB'f~!$G{7!st'w!s5,!'8u:L!1G\%Lf!8\''!0DI&!#By,!$57&La!8\'cSfH!$$62]3!59m%3]Q5dQ?jO1SM3Q;pQ?!2QE/!:T7$!#8u2!&7i91J!#8u4!#8r5K!-2PL!:R6%!#8~/!#8{~!#8{rd!vG:e!uM0!%5=U!,fz-!&`P@!#c2/;!%4W5!,fh?4QJe!7tu87V!s>$!,fSJ!29UE!,fSe!<2P~!<2PO!$_2D!%|`4!9U:$!#bD~!#bD1!'89H;{Q!,fn-;!,<t$!,fe%<?!,f_%;|!,wU/!&:l'!&_{~!&_{O!'8=+!#8@'f!&_i/!s5$!#7#$!s0$_!sI+0!&_vO!#Hh%fO1fup!605&Up+01Xp+01Y!&_t~!&_t~!&_tY!#y5,!:gb@!#vL'M!67<&!#9r%!#vd6!#vW0!sS$!$na1!:gi+SM4QM3O2SM!:q40HO1!s>$!#72$SM6O1SM7!#w_7M6!#w_,M8!#w_4M7!#w_4M9!#w_+M9!yi$!s-$!#w_%M!8cy2M!:r79e!v]Q!6KX$M!666'[QM4!#P4/!u;%:O1SM;Q1dQ!s1%<O!6K7EM:!uf'<QM;!u`'!v:/=!v3%!v`1M!206-SM>!wM+QM>!|?$!s-$!vW,?!vW-?!vW&?!vW,!3D^01QM:!vW:pB012!=PR$l!$<GF!8qxE3^2A!&,/$^!#hNGn!tFH!8r>i!s+$p!$;7B!s+$s!s+$!8qx>!#jN8!8qx03_3Hwl!v,$_!#in'!=:/%!|1,!#ir$=8!#ir-!8e60Z!8e6+!8YB%!8ds$!8cQ'!;$}'!s<01w!s2&!s@&O!;$}&!sL/O3Q61Q!=89-!=8U/M@!sm&!<b4+O2SMAQ!1i=0!6=p+!#85+!8]4%MB!s2+!1iJ$MC!sU&MBQ!8\O/SMD!%cE0!v0%!8Wv,63!tF&MC!6=s7!tK-!-DU$ME!s2-F!8>D,!s3$O!8>D,!-[y$MG!#IC-f!2pJ6f!-D62000SMH!#I@1fl!#[15MI!#I@/!=8^/!sF$J!#I4~!#I4f!9+}$!#H}1G!v//SMK!#AnA!8>/@!$+^'6HO4f9Q@tO4f1Q!=4Dc!8Ml%!12H'ML!$&ue!%V;$=m!8O{$MM!=5'=!=-w~!=-wA!5jJ$SM!$`,&1~!8N\%MOf8!8N9%!=,dxH!$>q&MP!s8-!#?g'!$>qOQ28fWfNfv!7y,T!#D<$!#\g~!#\gz!8;?9Q!=H:'MD!#5_3MEQ!;pI'MQ!#5J-Q!#5J$MGQMHQMIQ!#3v~!#3vhMK!$1UG!#3Y?6af3!5bS$:QAE!#3T$!='LE!#3#gMM!8IR=!=%&~!$56Q!~z+MOf9!~q'!=$C~!#K%'1}O2Q!~}1d!#3/jx!#3/R!}I%!#3/~!#3/~!#3/5!=$;<3!8GH8Tf!$/$$!&|?jff!&|<$dQ1Q!=W2,Q!=W@&!$&-'!9#x$fCf=faQ6sff!8GM,@i!#}%2!#E_$!%_P+`Q!3aL$uO2!;Uv$1!8FT-e!%`L7d!sj2^!sj&x!sj%!8G@-!9aU01ZQ6!2{k-]QCGf>Q!<~f2!9'L$M!>RQ-!<~{%!#E$2e!#E$6S!#E$2!/Ba5SMT!#E$0~!#E$2U!#g6~!#g6r!$]k91!$]k0MVQ75Q!<|o,B!3'?$!{/$!}r~!}rwQMRQMSQMTQ!wp~!wpjMV!19^'!#`[1BO1fQO!<z,~!<z,~!#4A&!1>l$!wW~!wWw!8B@%!#H@'!$`3'MW!s8-!#f6$!s0$_!sL+!8BRNBO1fnfpfsft!#<BR!w;%!}N~!}N~!}N~!}Nq!8BR/B!3Z3$!u@$!w>~!w>~!w>&!w8-!wJ%!w>~!w>L!&}V'MVQ7gQ!<XA0B!#FP'!}50d!}'H!&cP-!}i,p,2P0fe!}5$rp!88/~!88/~!88/dP!&`I=D!-,s%5Y!88/,Y!88/+e!$N+0!&]K&6!87l=1Q12Q!<W2&!s$,SMX!t1,MX!t1+!87i4e!&X~,!87i@@!#e/'!$G%$Q21QM!&X;-0!sX8!<VN'SMY!&Sc-84Q6|!s706Q6v!&dY+!85r,!=wf-O!2YG5MA!s[,!=Gh$!s@$5;Q!<S='8?Q9{O!&Pk-!2tH'O!&eLFEQ5Z!<]%:!<\n'!w;$O3SMZ!7tQ4f!w-:8EQ!v6'!<Ya-!8%|4@Q!<Y5-!vW0IQ!<XH08JQ!<X2,8KQ!<Wh@KQ!<W\08PQ!<VJ@Q2Tfhfgff!#tpB\fe!#ww&!#ij,!x6'2SM[O1SM\Q1dQ!s1%]!#s}1M[!#tY&]QM\!#sb+!6c8,M!6c8%M!6c8+M!2ai=!xJ6GQ5Zfh!xJ9!#nH$g!#Oq$!/@x$!xL7h!xL=!x57g!x52x!t34!xwC!<P]'SM_!xz21!$Tn-f!-=95!<Om'!/8~%!xv,!}$+!<OA-!}$7!#p{$!<X$-!sk1d!t&'!yl0!}A+1Sf!3{@4!y}-!wj5HQ5Z!<Tb2!&j9&8U!wZ8!<TO-!&j11!vR'!<Sy/`!w/8i!}$8aQ!<S`1cQ!<ST-dQ!<S<6!<S%+dQ!<Ru:eQ!<Rl:Q2Tflfkfj!}'Ei!}'6!-;n'SM`O1SMa!}'$!s1$b!}'3`!}''bQMa!}',!2d^,Mc!}'&!2d^+M`!}'<!&wG25Z!,o82!<Lv0!8z:+!|}:k!xI/!8'v?!x2$k!|}7!<N'/!sh,n!sh8l!|},d!xf0pQ!8Ii1!<KK&l!|j1!8&z,!<Jm-!|j=!3ri$!8O'&!sk'!8IM0!yM,yQ>C!yM;!&nQ3!u9'!<Nr-8!#>,8m!{d8}!8F82~Q!<N+,90Q!<Mb6!<MO'90Q!<MC991!8Di9Q2Tfpfofn!{bEm!{b6!-;?'SMeO1SMf!{b$!s1$g!{b3e!{b'gQMf!{b,!7R\,M!7R\%Mh!{b,e!{b<!8#@@!w'$o!z]7o!z]%!8<R1!7~m4!sh$!8<R'SMi!w_/9<Q!8<20!<G\'p!z]0!7~A-!<F~-!z]=!tm$!u1&!sk,>!#5+89DQ!8;h8!tg-FQ!u1'!<Jx-9!#;D8q!zU79HQ!<JK09IQ!<J5,9JQ!<Ik6!<IX+JQ!<IL99KQ9!7pg8ftfsfr!zSEq!zS6q!zS,jO1SMk!zS$!s1$l!zS3!>N=&MlQM!>N='SMm!zS-m!zS&!{R+QM!4tO=!uN%Q!v{8r!zM7!u'$!86I3!7zA4!sh$!86I79TQ!85~0!<DT't!zJ1!7ys,!<Cv-!zJ=!vo&s!zJ/XQ>!<:Z89\Q!85\6!xy$!<GZ,!7y%4!uP$!<GP79_Q!<G009`Q!<Fr,9aQ!<FP6!<F=+aQ!<F199bQ!<Ew4Q2Tfxfwfv!z5Eu!z56u!z5,nO1SMo!z5$!s1$p!z53!>T_&MpQMo!z5,q!z5-q!z5&!{4+QMn!z5=!ya$v!ya%!84w2h!w78w!w78iQ!84Q1!<A`&w!ya1!<AV,!88O$!sv&!ya<!sL/!sk'oQ!80Q0!we,qQ!80H4!xI$!<B7&9sQ!<Ay99t!3QT3Q2Tf|f{fz!xGEy!xG6!<?O'SMrO1SMs!xG$!s1$!4va2M!8=K&MtQMs!xG,u!xG-u!xG&!yF+QMr!xG=!v[$z!tW%z!v[-6zQ!8'x0!uw,{Q!8$<2!$>1%|!y6%|!sm$!$=E'!s<0!t>%!s9$!8$0%!#Dh%!sL/SMvO3Q9}!$>4/!<@9/!sm%!s9$[!s9'!$>-C!#rH'SMw!s5/!$=r%x!$>4&!%+&&!sC/y!$>76!#GD0aQ5!9Y+$Q59O5SMz!#G^,26Q1=f!#G97!sY,O!5/{&!<?a$p+01D!yh;!<?f7C!ys5p!7t='!un${!$MX/C!sI5O2SM!7`=,M!7`=%M!8+{+M}QM{!yf9!x{$!7`/+9~!w[&Mx!vN/!v70MZ!uv1!$Ae:p!<A[&SM~!s50N0!%/u,!s3$!3$$4!<?A4!t#1!:dx$N!uX$SN2!#4N-!<?76!7ru%SN3!sP0!<?,,E!#4{/!<>x1E!tF1!#5%+!sr-B!u#A!:Ga&!#6Z/:CQ!<@q0:EQ!<@X,:FQ!<@0&!y}&!$QB$p+!:fa$!'3J6!yu1G!yu9!3Xk+5dQ:!$BJ%SN4!y\,N4!y\%N4!y},!#40+!tl%I!uhAH!uh8!<=85!%fC&!sM/!<=',I!w`1!<<v0!>3K/!w`,!sp-PQ!<>80:QQ!<=w,:RQ!<=O$!w#&Np+01Mp+01L!w#HK!w#9K!w#0!,-v%SN5!w#-5!w#&!-SG<!<;M6L!vJ6!<;C,M!vJ1!<;60M!tm+!<<;'!vH0ZQ!<;|,:[Q:YO!7oVH!v55O!v59O!v50\!v5'!<MT,N!<MT%N6!v5=!<:,,P!uf1!<9{0Q!tF+!%36'Q6!2{N:!u,$R!u,9!%'B$N7!u0+`O1SN8O2SN9O1SN:O1QN9O!+_#%N;!2z@'!;4q2!2z@9N!-SH'!t?-1SN<O1SN=O2SN>Q!0k'&!;7QP5!<<@3!uP1!4a/'SN?Q:eO2SN@O3SNA!uA&B!w`%f0!wZ$A!wZ3!uB$!&'Z&1_!u?$SNC!t{N!t0'!v$'@O1Q:l!<85B`!v,]N?!t%$!0tl4!v,&!tL$!$%I%S!ufA!wq'!t[_Q:d!t\?f0!t[D:v!#=$%!tF%!9re$!%4~%!%D]&N7g02V1!$<u_O!'B+4!<9:,!#b?/q!#B5%!s=2Z!tw&!s=%f_!<8'+P!<8'0q!%BP$NDQ1!%BP=!v/'!%7t&NE!%7t/!4Pi%NEp+01LQND!9\w$1O6Q:zQ!<7\6q!/|q$NF!tE3!wF+!t;-!<0A0T!/};$NGp+01NQNFfl!/}8&;1Q!<7&0q!%@{$NH!uT7!%@q'!uT4I!t?2;3O2QNIp+01KQNHfl!%B-&;6Q!<6M0q!%@%$NJ!t?3o!uN6K!t539O2QN!80t%NJfl!%A&&;<Q!<5p0q!%?9$NL!t53r!t56M!t53?O2QNMp+01IQNLfl!%@:&;BQ!<5;0q!%>0$N!$Au0!sm$V!&l90N!&zH&LrQNOp+01HQNNfl!%?J&;IQ!<4Q0q!%=T$NP!t%8!&j/-NQ!t%'wQNQp+01GQNPfl!%>n&;PQ;RO6!%61~!%61u;ZQ!<,q,0!#8t&20!;M8&!&Ym~!&Ym}!wM~!wMx^Q!<'\30!#=;$R!s5,p+01aO!$AW~!$AW|!wV~!wVwcQ!;y/00!$AG&NS!s8-1i!|D4Q!;y/O!xC&]p!7yP&bp!3+S&d!$Vt~!$Vt~!$VtP+01D!y3~!y3x!:z0-!%E=/p+01@O!;v:~!;v:~up+!;v5/f~OTQN=Q!;v2'RO1!wq~!wqxnQ!;tj,0!'g?'!uj$!%1Z~!%1ZzN8Q;pQ:`!wN~!wNxzQ;~f0QNRQ!#6?0!$PIJ!sT%d!#@%/!s'$a!#6&W!$r%~!$r%{!%7K,!#O_$p!#OX%!#Q+>N<QN9O3SNT!#Q#-N>QNC!#Pj0eQ1_QNT!+p;'!s_&O6Q1i!s>&2!s>1!tYJN;!#[2,;!#[2%;!#R92!&/0&N9!&/0'N9!{L~!{Lv!$p1G!;e^3!;e+,Cx!%Ip+C!:RD'!$sjD!;d,bcQ4RQ!?1J'!%$_k6R!;dy0!&+a4!;^}~!;^}S<>Q1wf1!&&P%!%$p%7f2!'$\$f5O2Q!;]A~!#5t6d!#5~<!#`d'!&%-6!#O'2@f[!#6/a!#4a$!#K;~!#K;v2!&$g/!#fX,!#zL$!#@b&!&%>8N!'7J%N:!&%>Z!s+$g!&%8h!s+$!%\I%!#ywGM}!#6Y&SNUeQ!s&-!t?$!&%D4!==t'My!#xW;!&#E$!#xW6M!#kI&!#x?%V!#x?-V!&%6-!8kz$!;]B$!u9$!'~l%p!8kc&N1O1SNWO2SNXQN1!#bb4G!#bb%F!#bK0d!#bb%!s=2!;]B&!s=%fRf2O6Q!;\Q$C!&$]YH!&$]$NY!s~%!#p5$E!&$]J!s],QNX!&$]-N!0tv%!s1$QNW!&$]/NXO1!s:%!;\G'<LQN2O3SNZeQNZ!%u\,d!#d|%[!#]l-:=!#]b+\!#_r/G!#df%\f~QN[f_!#dc&<PQ!;[~0N3!%xf+!;[~3NXO1SN]!#cI$!;[~3?`!&#d,!;[r&!sY%^O!%yI0d!#d\%!&&\/<X!u4,!&&F0G!#dF%`f}QN_f_!#dC&<VQ!;[HA!#}p'e!sK:!to&!&&<&!tq09O2SNb!tq0^!tq,c!tq39O2QNcf|QNbf_!#e#&<\Q!;Z}9!$$&%e!sA2!t_&d!t]5?O2SN!0hE/<d!t],f!t]3?O2QNff{QNef_!#eO&<bQ!;ZZ9!t]3!;ZW&!t]%g!t]5EO2SN!89\/<l!t],i!t]3EO2QNifzQNhf_!#f'&<jQ!;Z30<iO3SNjeQNj!t<1LO2SN!&%g/<t!t<,l!t<3LO2QNlfyQNkf_!#f>&<rQ!;YZ0<qO3SNmeQNm!;YM0!$,_%nQ2oQMK!#>D$SNo!%jc5H!%&J5Np!%&J0!?V]'pB1!sF$q!%&J~!%&Jr!8N^%!%&J3!%O;$!%&J&Nr!$sb1!4;w%TO!;Y>~!;Y>~!;Y>/E!#?9'!$2Y+!%|Q2N^!#?4%^!sB+NnQNoQNpQ!xa~!xajNr!;Y>1!&k1-frO!;Y>~!;Y>~!w`$!~+$seQNs!%|<+N1!xJ0!%|<-N1!x;%!%|<$h!#JJ&!$9'&!y&1!%|<,N]!xs&O!;X72o!y[1!s5'!|_0E!#S3&!yj/d!yj&d!sQ&N!+BX$!;XK-2!sf/!#iF'!t,$!%|63N!-[@%Ng!%|6'r!sD'!%|60!st&w!s5,!%|6:Na!sO%Na!%|6'!#5Q$!$<V/!%|6&N]!%|63!#FkH{!#Fk+teQ!s&-!#Fk8!%|u<M!;Yz9!9H-@Mv!$5$1!9H4+!$Iy,!$B=+Nu!$C%'!$GM/!xS%SN!6@a,N!6@a%N!6@a+N!6@a9e!tzH!$Kl$NuO1SNwQ1d!s1&x!$KK1!tq+NxQN!=ds+N!=ds,N!=ds%Ny!tiE!wB$!%fd10!%fd_!s+$n!srH!%f8~!%f8;!%eX+p!%eQ'!z6=!@~-%!z6,!sg3!;Y4$n1!sf$12W!sf%12r11122f>!'4w$!&+g$`2r!t[$3`Q2TfYfXfW!x}=A!$Qt2V!zy&!=pG$!2^Z'SNzO1SN{!yI$!s1$|!yI3z!yI'|QN{!yI,}!yI-}!yI&!;bN'QNz!yI1!t],!$Va$!,hj$!tr0h!tu0G!tu2~!|j'[QN!9NW&!s@$O0O1SO1Q1dQ!s1%2!t#/2@!%pW2O0!sp&O!4ys+O!%pW-!2,K$!~Y1hQO3!tA$SO!9%L+QO4!~D$!s-$!v7+O!$Cc,O!$Cc%O!$Cc'QO!>3201QO!A,^3!x#:@!v01O6O1SO7!tV$!s1$8!u'2O!9a;&O8QO7!tn,!%ur,O!%ur%O!%ur+O6!x#1!tk1!s41!#4Q-!zO=aQ1Bf!+hC$!sT%i3a3HK!''~$ai3b4Hfr!%r7$!#7y$Z!}i+!#Yy9i3c2R!sX%c!}oCi3d4HfoL!t<$d!#9t$!}w-d!%q'Bi3e3Hwb!se$!#5F$[i3f2Bo!se$fi3g2Bi!s2$gi3h2B!u9$3hi3i2Bh!s2$ii3j4Hlen!s4$ji3k4Hopd!s4$ki3l5Hdis!'8M$li3m3Hop!s3$mi3n3Hg!'7@$ni3o3Hg3!s3$oi3p3H!7%v%pi3q3H!7&:%qi3r3H!+{w%ri3s3H2!,Rc$si3t3H!#eN$3ti3u3H2!st%ui3v2H!ss%vi3w2HM!s2$wi3x2HK!s2$xi3y1F!s1$!80%$1i3z4regs!s:$zi3{5regs!wg$3{o").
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
