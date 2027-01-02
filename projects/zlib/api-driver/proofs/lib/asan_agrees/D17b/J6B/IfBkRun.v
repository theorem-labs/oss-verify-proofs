(*            (E24b, IfBk6): inflate_fast's loop, exit and post in inflateBack's mode: J6U/If6_run with
   WB = P0 and the back-mode model (fast_trip_bk, inflate_fast_bk).  The safety check is J6S/InffastSafe's
   trip_ok with the window length taken as the output length (the window IS the output buffer). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_7 If6_8 If6_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import Ifw1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import Ifw2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import Ifw3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import Ifw4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import Ifw5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import Ifw6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfBkModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import IfBk5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import IfBk7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6B Require Import IfBk8.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IfBkRun () := KReplay.lz_vm "##qDC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arr!t><4prod!t^/!v^4Z00C9!tZT3J6U:InffastCtx6MEMINV!uKV4D17b3D6U6Segs6u8s6u_segs!v?m7arr_len!sxf<InflateState9ic_outbuf!un\J6U5If6_16SAVED6!wPYS!wP/ffx_of!soYB6IfwCtx:MEMI_saved!soV2E16SymAux6fcells!z\<3nat00C46Stdlib5Lists4List2In!vse9!vs%_ok!tP25Logic3and00C5!tL&6ZArith6BinInt1Z2le!#3}=Z01!s`<3add!sC<6of_nat!t%@2C<!ur\B7IfBkRun3FXG4Walk4xmemK!#4@B1K!#3J@1!xx`@!xx%_store_farC8!stT7CatExec6wbytes!t^Y:SymEx2Expr2zw!#9z:?!s<26BvBase=Z_to_le_!tO$K!{=@2!sEA1!{E_8InflCtx69msg6_addrC!{H78eq_ind_r!x&`3sep!|O82or00K!s@;!|-=>pow_pos_nonneg!#7>r;is_distbits!~<>t!}v=pow!ug84True!#39=:pow!uK'!#5'&9micromega9SatDivModCZ_mod!sP&!sW'!#37;modulo!vDs:is_len!vC$!t%r7is_bit!|/=4list01I!vB5:ZM!s1';!u~%!t^$!#B0=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op203K!v=A1!#;KC2!wF<8B!ul&C!zs@CZ!sT$Checker_sound!#5x8eq01!x==bool!#6Z3!sF31I!t$;0!ttA=!tt0C!{G<4fi!u5;or02C!vm<length!#=z]D!sh%_!#<_1!xtG5!yfE7!#GEY9IfwLayout=isl_scalars_wI!#6?q=i!s3%_state!#P;g!#L$1set_mode!v#hw_upd!sui@!su$write_other!#M$Y8IS!sw%8isl_SIZE!#5QE6!sJF3!#B%YMemRel9!s7$_out!#Szd5FFall!#<RA2!t}`@!t}+_!#HB^!st&;sub_frang!sobA!so-_later!u\a!su/here!stacell!{$b!st,?!st-sam!tia4cell!#9&75False!#[PZ!~m8!#HL?3sub!sC=div!#[Dl6wrap32!swf;!#6A%Fast6x_last!s|r5x_end!#8<xhold!xMn!su$!#Z@b69exit_mem6!uky!#LLv8ic_input!#AO73and01!#AP+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI!#XDI<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'38symmetr!sQF<eq_S!sT%ic!#69;7add_0_r!#V|Bdiv!#V|0".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* InffastSafe's loop check over the back-mode trip *)
Definition loop_ok_bk (x : ffx) (s : inflate_state) (IN ON : Z) (fuel : Z) (f0 : ffs) : bool :=
  iterZ fuel
    (fun f => if trip_ok x s IN ON ON f then
                match fast_trip_bk x s f with
                | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (exit_ok f')
                | FBreak f' _ _ => inr (exit_ok f')
                end
              else inr false)
    (fun _ => false) f0.

Definition ff_ok_bk (s : inflate_state) (c : icall) (r : iregs) : bool :=
  loop_ok_bk (ffx_of s c r) s (arr_len (ic_input c)) (arr_len (ic_outbuf c))
             (8 * ic_avail_in c + ic_avail_out c + 80) (ff0_of s c).

Definition ff_loop_bk (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80)
    (fun f => match fast_trip_bk (ffx_of s c r) s f with
              | FCont f' => if (f_in f' <? x_last (ffx_of s c r)) && (f_out f' <? x_end (ffx_of s c r)) then inl f'
                            else inr (f', None)
              | FBreak f' mode msg => inr (f', Some (mode, msg))
              end)
    (fun f => (f, None)) (ff0_of s c).

Lemma inflate_fast_bk_eq : forall s c r,
  inflate_fast_bk (mkW s c r) = let '(f, mm) := ff_loop_bk s c r in If6_run.ff_post s c r (ffx_of s c r) (If6_run.ff_fin f) mm.
Proof. intros. reflexivity. Qed.


Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 : Z}.
Context {LFX DFX : Z}.
Variable C : iff_pre_w s6u_segs LFX DFX ROD6_LO ROD6_HI IMG6_TOP mem sp ra s c r ZP S I0 P0 P0.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6 sp ZP S I0 P0 P0 X (is_lenbits s) (is_distbits s) LC DC).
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
Let HW0 : 0 <= P0 := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : P0 + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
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
Let HWpos : 0 < WN -> 0 < P0 := proj2 (ifp_hi C).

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
Local Ltac chase :=
  repeat match goal with
  | |- getr ?R ?k = _ =>
      first [ assumption
            | match goal with
              | Hf : forall r0, reg_in r0 _ = false -> getr R r0 = getr _ r0 |- _ => rewrite (Hf k eq_refl)
              | Hf : forall r0, getr R r0 = getr _ r0 |- _ => rewrite (Hf k)
              end ]
  end.
Local Notation FB := (FB (s:=s) (c:=c) (r:=r)).
Local Notation CINV := (CINV (LFX:=LFX) (DFX:=DFX) (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
Local Notation BINV := (BINV (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
Local Notation SIMRES := (SIMRES (LFX:=LFX) (DFX:=DFX) (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
Local Notation SIMRES_steps := (SIMRES_steps (LFX:=LFX) (DFX:=DFX) (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition xmem (m0 : word -> option byte) (mm : option (Z * option Z)) : word -> option byte :=
  match mm with None => m0 | Some (md, mg) => brk_mem m0 ZP S md mg end.

(* [comment removed for export] *)
Definition XINV (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) (mm : option (Z * option Z)) : Prop :=
  getr R 2 = zw sp /\ getr R 10 = zw ZP /\ getr R 11 = zw S /\ getr R 12 = zw (I0 + x_last X) /\ getr R 21 = zw (P0 + x_end X) /\
  getr R 16 = zw (I0 + f_in f') /\ getr R 22 = zw (P0 + f_out f') /\ getr R 14 = zw (f_hold f') /\ getr R 15 = zw (f_bits f') /\
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  FB f' /\
  exists m0, MEMI (SAVED6 S P0 P0 regs0 X) m0 (f_ob f') /\ m' = xmem m0 mm.

Lemma CINV_XINV : forall regs0 R m' f', CINV regs0 R m' f' -> XINV regs0 R m' f' None.
Proof.
  intros regs0 R m' f' (HK & HM & Hg3 & Hg4 & H16 & H22 & H14 & H15 & HFB).
  destruct HK as (K2 & K10 & K11 & K12 & K21 & _).
  unfold XINV. repeat (split; [assumption|]). exists m'. split; [exact HM | reflexivity].
Qed.
Lemma BINV_XINV : forall regs0 R m' f' md mg, BINV regs0 R m' f' md mg -> XINV regs0 R m' f' (Some (md, mg)).
Proof. intros regs0 R m' f' md mg H. unfold IfBk7.BINV in H. unfold XINV. cbn [xmem]. exact H. Qed.

(* [comment removed for export] *)
Definition LRES (regs0 regs : bvmap 5 word) (m : word -> option byte) (res : ffs * option (Z * option Z)) : Prop :=
  exit_ok (fst res) = true /\
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x160)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x768)) : word) m' s6u_rom) /\ XINV regs0 R m' (fst res) (snd res).

Let mstep : ffs -> ffs + (ffs * option (Z * option Z)) :=
  fun f => match fast_trip_bk X s f with
           | FCont f' => if (f_in f' <? x_last X) && (f_out f' <? x_end X) then inl f' else inr (f', None)
           | FBreak f' mode msg => inr (f', Some (mode, msg))
           end.
Let okstep : ffs -> ffs + bool :=
  fun f => if trip_ok X s IN ON ON f then
             match fast_trip_bk X s f with
             | FCont f' => if (f_in f' <? x_last X) && (f_out f' <? x_end X) then inl f' else inr (exit_ok f')
             | FBreak f' _ _ => inr (exit_ok f')
             end
           else inr false.

Lemma loop_sim : forall n regs0 regs m f,
  CINV regs0 regs m f -> getr regs 9 = zw 14 ->
  match iterK_nat n okstep f with inl _ => false | inr b => b end = true ->
  LRES regs0 regs m (match iterK_nat n mstep f with inl f' => (f', None) | inr r => r end).
Proof.
  induction n as [|n IH]; intros regs0 regs m f HC H9 Hok; cbn [iterK_nat] in Hok |- *; [discriminate Hok|].
  unfold okstep in Hok. unfold mstep. fold mstep. fold okstep in Hok.
  destruct (trip_ok X s IN ON ON f) eqn:Ht; [|discriminate Hok].
  pose proof (trip_sim_bk C regs0 regs m f HC H9 Ht) as HT.
  destruct (fast_trip_bk X s f) as [f'|f' md mg].
  - cbn [IfBk7.SIMRES] in HT. destruct HT as (R1 & m1 & Hms1 & HC1).
    pose proof HC1 as HCc. destruct HCc as (HK1 & HM1 & Hg3 & Hg4 & A16 & A22 & A14 & A15 & Bh & Bb & Bi & Bo).
    destruct (blk_LATCH C m1 (f_in f') (f_out f') R1 HK1 A16 A22 ltac:(lia) ltac:(lia)) as (R2 & Hms2 & HK2 & A9 & Hfr2).
    assert (HC2 : CINV regs0 R2 m1 f').
    { unfold IfBk7.CINV. split; [exact HK2|]. split; [exact HM1|].
      split; [rewrite (Hfr2 3%bv eq_refl); exact Hg3|]. split; [rewrite (Hfr2 4%bv eq_refl); exact Hg4|].
      split; [rewrite (Hfr2 16%bv eq_refl); exact A16|]. split; [rewrite (Hfr2 22%bv eq_refl); exact A22|].
      split; [rewrite (Hfr2 14%bv eq_refl); exact A14|]. split; [rewrite (Hfr2 15%bv eq_refl); exact A15|].
      unfold IfBk7.FB. lia. }
    destruct ((f_in f' <? x_last X) && (f_out f' <? x_end X)).
    + specialize (IH regs0 R2 m1 f' HC2 A9 Hok). revert IH.
      destruct (iterK_nat n mstep f') as [f''|[f'' mm]]; intros [Hx (R3 & m3 & Hms3 & HX3)];
        (split; [exact Hx|]); exists R3, m3; (split; [|exact HX3]);
        (eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]).
    + split; [exact Hok|]. exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply CINV_XINV. exact HC2.
  - cbn [IfBk7.SIMRES] in HT. destruct HT as (R1 & m1 & Hms1 & HB1).
    split; [exact Hok|]. exists R1, m1. split; [exact Hms1|]. apply BINV_XINV. exact HB1.
Qed.

Lemma ff_loop_sim : forall regs0 regs m,
  CINV regs0 regs m (ff0_of s c) -> getr regs 9 = zw 14 -> ff_ok_bk s c r = true -> LRES regs0 regs m (ff_loop_bk s c r).
Proof.
  intros regs0 regs m HC H9 Hok. unfold ff_loop_bk. rewrite iterZ_nat.
  unfold ff_ok_bk, loop_ok_bk in Hok. rewrite iterZ_nat in Hok.
  exact (loop_sim _ regs0 regs m (ff0_of s c) HC H9 Hok).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma xmem_saved : forall regs0 m0 ob mm, MEMI (SAVED6 S P0 P0 regs0 X) m0 ob -> fcells s6u_segs sp (xmem m0 mm) (SAVED6 S P0 P0 regs0 X).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$5Vp%1p%2p%3p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1g002iS15Q10Q12!s%4!sO&6O1S17!s2%8O1S19O1S1:O1S1;O2Q1;g003LS1<Q!sp&!sR&=O1pB1!t^%3nQ1<g005<S1>g005\S1?Q1<Q1?O1O2S1@!t\$6:g007CS1Ap,3memp,2spg008OQ1?g009ap,1cO1O2p,2ZPp,1Sp,2P0g00;;S1B!s7+!s'$f3g00<Dp,1sp,1cp,1rO3S1CO5f2f1O:g00=MQ!t:0!sN%!t%/Q!s|44Q1CO5S1Df3f2f0O;g00>VS1E!sq$2spf3Q1DO4Q1>!s%$?g00?ZS1FO2S1GQ1?O2S1Hg00@9Q1Hf!t066!t0&IO3S1Jg00@P!sH27Q1Cf1f0O7i202HepB0120i211!s1%1Q1HQ1J!tN$GQ1?p-0f1!t\%Q1F!s4$g00A\g00B7S1Kg00BSS1Lf!wS$MQ!s8$C1S1N!sO$CNS1Of0O1O2g00CnS1P!yD44O1!s$,S1QO2O2i221pi231oi241wn2001122000120123124i251z!s?&1!s?'2125pB1120!s+$1!y@$@Q!w%,g00DLS1Rf6f0O2!v`57!v`$O4f3!s^$!un%!z+%!sl-Q1Rf8g00E^S1SQ1@f0O2!st79!st'0!sn0<!s4$!st0<Q!so$g00F@S1T!sU-!yA$4!t-9=!t-/g00F`S1U!s},Qg00Gnf=g00I0Q1N!z_$Q!wI31!}g&!wI,VO2S1W!|g$J4S1Xg00K1S1YQ!s%7g00KP!sb,Z!s1,[g00KoS1\!xo%S1]O3!u:5>!zr&^!to$1S!tn$7O1S1_O2S1`Q1XQ1Zf3O2S1aQ!uU0f=Q1^Q1WQ1]f9g00M>S1bQ1FQ1[Q1Fg00M\S!}M$!sT$!sO$!zK%4i261n!{W$6p,6Hd_spZQ!sQ,!vG<!vJ'S1d!u^,eO1S1fO4g00N]S1gQ1K!w3%!sr$O2S1h!sw$O2S1i!sC+ZPQ1fO2!sM$O2S1jQ!ty3Q1[O1S1k!xN%ig00O7S1l!sh$hQ1WO2S1m!sv%!sW$kO2S1n!sw+og00OQS1p!u?'!u0&qg00P9S1rp,1s!w_%sg00QUS1tQ1LQ1qO2S1u!t#$LQ!sM,Q!sE$g00R1S1vQ1q!sB-S1wO2!#7[$!s+%S1x!sg'!su$yg00RNS1zg00RjS1{!sf/f1O3pB0000i272Ha!w_$7S1|Q1yQ1z!so'!t1/!sF$}g00SNS1~!yN%_O2S20!sT%p,1SO2!s`'!s@$1!s4%g00T?S22!sZ+!u/223Q1p!tl$P!xa'1Q!x]%S24O1S25O1S26O2S27Q!vF+26!v@'Q!v;%!sH%8!t+39!uJ'!ux$26!ur,!ul&2:!ul0!sh0!sF$;!tn-8O1S2<O2S2=!tY-<!tY3!sH$>!tY3?!tY1<!tY5@!tY1>!tY3A!tY%g00T_S2B!x|+2C!t\-B!yW1!tb'!sT-D!th3E!th1B!y=3!tn'F!tn1D!tn3G!tn+V:S2H!t@,I!tn-H!tn9!sT-J!tn3K!tn1H!tn;L!tn1J!tn3M!x9-9O1S2NO2S2O!tk-N!te3!sH$P!t_3Q!t_1N!tY5R!tY1P!tY3S!tY,!{L%TO2S2U!tY-T!tY3!sH$V!tY3W!tY1T!tY5X!tY1V!tY3YQ1~!#5w%!}o$Z!~1'2ZPO2Q!~#'Q22!sL,!tT3[Q1?!#;Z$WRS2\g00X2S2]O1g00X^S2^Q!s3&Y!#BG%Y\S2_Q1?f2O2f1g00Z:!#E:$4S2`g00ZXS2a!s8$g00[6S2bg00[ZS2c!s;'\ES2dg00\dS2eQ2eg00]DS2fg00]dS2gQ!sQ&Q2dQ!sG$Q!sB$^HS2h!tR%_3S2i!s1&VS2j!u:$3O2S2kg00`9S2l!s9$QO2O3S2mg00`\S2nQ!sQ&!#82%2S2oO4g00aCS2pO7S2qg00acS2rQ2eO1Q!tZ9Q!tU$Q2mQ2nQ!tV$Q2oQ!tA&VO2S2sO3O4Q2pO7O8g00bE!sm,fO2S2tg00bgf0f2g00cYg00d3S2ug00dSS2vO2g00e3Q!s8$eMf0f2O2Q2vO3dg00f9!t7$Lf1O3O4S2wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y|$;i2<4__x2!s4$!#BN$?!yM$Nf0!#='$2xf!vI$y!s=&1!s=&zQ1Nf2!uh$!zW0;!s+$<f0!#I]%2spfAO3i2=7__arith!tV$=i2>7__sat65!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s7%70!s7$Ci2D!s7&1!s7$Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G!s7&4!s7$Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7%8!tx%MO3i2N1H!wO$Nf0O1Q1jg00fXS2{Q1mQ1oQ1sQ1xQ1|Q1}Q20Q23Q27Q29Q2:Q2;Q2=Q2?Q2@Q2AQ2CQ2EQ2FQ2GQ2IQ2KQ2LQ2MQ2OQ2QQ2RQ2SQ2UQ2WQ2XQ2YQ2ZQ!~i'Q2\!~R$Q!~Z&Q2`Q!~0&Q2b!{w9!|6@!|0%k!|0'f!}K%|!|L$o!|6&Q!}%Ii!sw1sO3S2}!t#'_O2S2~O3S30!t&0O8Q2tQ2w!w,$!wU%!wJ%:!{i%!{a9fO2S31f1!#AS%N!{a&VO2S32!t;%33f!{a=sp!{f$fAO!ym%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$MO3!yQ,n20010!s#$211000!s'$i2O4Hse!~u%Og00g2S34Q1=Q1]O2S35g00gRS36Q1[Q!#KT'37O6!z8~!z8+!z54_Q1?f!tP$8!z?a!y5%!#SW4!s%8eO1O1S39O1!s$7S3:O2!yt$k!zxQ!tR%LO2S3;!sf0!z\C!zS&3:!#T6$M!z,/!z#+4Hsp0O!#5#$!z#~!z#%!#?L'spO2eS3<!y4~!y4<!y&cmg00hbS3=g00iIS3>!wl-qO2S3?Q10Q25O1O3S3@!x[QmQ2nQ!sy%3?Q1:O3S3A!x^OtQ2xQ28!#4&$2z!#E]2!xg11!xg~!xg5h!t[$eS3B!xe~!xe{3;Q3=!}2,S3C!x@I!}j&}!x2Q1Lf0O2S3D!#HV%32!x46ZPp,4HZP!}u~!}u7Q1WO2eQ!#[M,!#;,&!#[C'2!z5&0126!~A~!~A||Q3=Q!}qR!#>y$!}cS31!}c+33!}c9!xU'!}c~!}c6n!}c%Q35Q37O6f8O>!xa'Z!s+$!#_0,`!#a''!xa%S3E!#a%&S!#a%/!#bY%!#`},!#;t-S3FO4Q!#`k%h!#\M$S3G!yt%!sc$3F!#`\+3H!tR4Q1ZO1S3IO4f0Q3GQ!#`W+`O2S3J!zf'`Q3IO2S3K!sr+L!#GG~!#GG`qQ!#PbW~!#PW,!#FCM!#Nj$!#N`'_!#N`<1S!#N_'!st$!#E|~!#E|3Q3HQ2{Q3JQ!x%~!x%d!#LJM3FO2O3S3M!#LJe~O3S3N!#F;,6O1S3O!t/%P!#LOd3FO2S3Q!#LO3_O2S3RQ3OO2S3S!#LOA1S!#LN~!#LNR!sN$OS3TQ!#LD%aO2S3UQ36!#p#&3VO6Q3<Q!#@K~!#@K^!#?vP3N!#:EM!#?l+R!#:=41Sp,3HS!#?j~!#?j7`O2eS3W!#:20!#8,&!#?m5S3X!#EL~!#ELzM!#?pVP!#?pWQ!#?p+S!#?p7!xY&!#?n~!#?n33K!#JS&YQ3UQ3V!#?q&!#}q/=!#}q$Q!#}l03!s<$?f0O2!#}t&^O4ei2P1!#uV$P!#^j$!#{6/;!#|,4<!#|,$3ZQ!#{q'1O2S3[f7!z=,3EQ!#3D'3[O2S3\!#3D%!sR$]!#3D'!zr/3XQ3YQ3\Q3]O6f6!uN4;!uN81Q2r!s0$!uL&3ZO4en101123!#5,$1250!#e|$3i2Q2md!s2$Qf1f0O2!$'p/112512!#5v$2f0!t+$!tR15!t<$@!#qt$I!t85200i2R3Hin!w|$Ri2S2HS!s2$Si2T2HM!t'$Ti2U2mm!s2$Ui2V2ob!s2$Vi2W2m!#nw$Wi2X5regs!s5%Xo").
Qed.

Lemma xmem_mapped : forall regs0 m0 ob mm, MEMI (SAVED6 S P0 P0 regs0 X) m0 ob ->
  mapped (xmem m0 mm) sp 160 /\ mapped (xmem m0 mm) ZP 112 /\ mapped (xmem m0 mm) S 7176.
Proof.
  intros regs0 m0 ob mm HM. pose proof (MEMI_FINV _ m0 ob HM) as HF.
  pose proof (FINV_map_sp _ m0 HF) as M1. pose proof (FINV_map_Z _ m0 HF) as M2. pose proof (FINV_map_S _ m0 HF) as M3.
  destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; [| | split; [exact M1 | split; [exact M2 | exact M3]]];
    (split; [|split]); repeat apply mapped_wbytes; assumption.
Qed.

Theorem inflate_fast_bk_run : forall regs,
  getr regs 1 = ra -> getr regs 2 = zw (sp + 160) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> 0 <= ir_out r < 2 ^ 32 ->
  ff_ok_bk s c r = true ->
  let '(f, mm) := ff_loop_bk s c r in
  exists R m0,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_inflate_fast) : word) mem s6u_rom)
                   (mkst R ra (exit_mem6 (xmem m0 mm) ZP S I0 P0 (x_last X) (x_end X) (f_in f) (f_out f) (f_hold f) (f_bits f)) s6u_rom)
    /\ getr R 2 = zw (sp + 160)
    /\ (forall k : reg, In k [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R k = getr regs k)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ MEMI (SAVED6 S P0 P0 regs X) m0 (f_ob f) /\ FB f /\ f_bits f / 8 <= f_in f.
Proof.
  intros regs H1 H2 H10 H11 Hir Hok.
  destruct (prologue_step C regs H10 H11 H2 Hir) as (R1 & m1 & Hms1 & HK1 & (A16 & A22 & A14 & A15) & HM1 & A9 & Ag3 & Ag4).
  assert (HC1 : CINV regs R1 m1 (ff0_of s c)).
  { unfold IfBk7.CINV, ff0_of, IfBk7.FB. cbn [f_in f_out f_hold f_bits f_ob].
    split; [exact HK1|]. split; [exact HM1|]. split; [exact Ag3|]. split; [exact Ag4|].
    split; [exact A16|]. split; [exact A22|]. split; [exact A14|]. split; [exact A15 | lia]. }
  destruct (ff_loop_sim regs R1 m1 HC1 A9 Hok) as [Hx (R2 & m2 & Hms2 & HX)].
  destruct (ff_loop_bk s c r) as [f mm]. cbn [fst snd] in Hx, HX.
  unfold exit_ok in Hx. apply Z.leb_le in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  destruct HX as (B2 & B10 & B11 & B12 & B21 & B16 & B22 & B14 & B15 & Bg3 & Bg4 & HFB & (m0 & HM0 & ->)).
  pose proof HFB as (Bh & Bb & Bi & Bo).
  assert (Hh64 : f_hold f < 2 ^ 64) by (pose proof (Z.pow_le_mono_r 2 (f_bits f) 64 ltac:(lia) ltac:(lia)); lia).
  destruct (xmem_mapped regs m0 (f_ob f) mm HM0) as (Wsp & WZ & WS).
  unfold mapped in Wsp, WZ, WS.
  destruct (blk_EXIT C regs R2 (xmem m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)
              B2 B10 B11 B12 B21 (xmem_saved regs m0 (f_ob f) mm HM0) Wsp WZ WS H1 B16 B22 B14 B15 Bb ltac:(lia) ltac:(lia) Hx ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & C2 & Ckeep & C3 & C4 & _).
  exists R3, m0. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
  split; [exact C2|]. split; [exact Ckeep|].
  split; [rewrite C3; exact Bg3|]. split; [rewrite C4; exact Bg4|].
  split; [exact HM0|]. split; [exact HFB | exact Hx].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Notation LF := (FFall sp P0 (arr_len (ic_outbuf c)) ZP S).

Local Ltac cwo :=
  apply cell_write_other; rewrite ?length_Z_to_le_bytes; [ | lia | cbn; lia | lia | cbn; lia | cbn; sep_solve ].
Local Ltac cso :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; [ | cbn; lia | lia | lia | lia | cbn; lia | cbn; sep_solve ].
Local Ltac fwo :=
  apply (islw_write_other s6u_segs _ _ _ S); rewrite ?length_Z_to_le_bytes;
  [ | lia | unfold isl_SIZE; lia | lia | cbn; lia | unfold isl_SIZE; cbn; sep_solve ].
Local Ltac sfr := first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; sfr ].
Local Ltac awb := apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; [ | lia | cbn; lia | cbn; sfr ].

(* [comment removed for export] *)
Lemma xmem_out : forall m0 mm g, cells s6u_segs m0 P0 1 1 ON g -> cells s6u_segs (xmem m0 mm) P0 1 1 ON g.
Proof.
  intros m0 mm g H.
  (*     (G06): as exit_out *)
  first [ solve [ clear - H HZP0 HZP1 HS0 HS1 HP0 HP1 HON Hd_PZ Hd_PS;
                  destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; [cso; cso; exact H | cso; exact H | exact H] ]
        | destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; [cso; cso; exact H | cso; exact H | exact H] ].
Qed.
Lemma xmem_scalars : forall m0 mm, isl_scalars_w s6u_segs LFX DFX m0 S P0 s ->
  isl_scalars_w s6u_segs LFX DFX (xmem m0 mm) S P0 (match mm with None => s | Some (md, _) => iset_mode s md end).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##oap%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1O1S14!s,%5O1S16O1S17O1g003LS18Q10Q11Q!sJ'9O1pB1000Q18g005<S1:g005\S1;Q18Q1;O1O2S1<!sh$ilS1=g007CS1>p,3LFXp,3DFXf1p,1Sp,2P0p,1sO7!sb$<Q1=Q!sO1g00DLS1?f3f0O2!s[+!sU%g00k;S1@f0Q1:Q!tO,Q1@f0g00l[S1Ap,1sf!tb$Bi201pi212mdi221on2001120000120121122S1Cp,1si232mmn101123000210!sO$O7f1!tw$!t>1!u,3Q1?f5g00E^S1DQ1<f0O2!u50CO7f0!si08!s4$!so79Q!sj$g00F@S1E!s\-f2f0O4!t%2!uh%2O2!t1&g00n5S1F!vx5Gnf:g00I0g00C1S1Gp,2ZPg00CnS1H!yH21:S1IQ!yK'!yQ'JO2S1K!x[$J4g00K1S1LQ!s%7g00KP!sc/!sg%Mg00KoS1Nf0!yP%OO3!y20f3g00oD!u42f:!sK0Q1KQ1Of8g00OQS1PQ!u5&!t|$S1Qg00P9S1R!z'$!t5$Sg00QUS1Tg00BSS1UQ1QO2S1Vg00B7S1WQ1UQ!sW,Q1TQ1Ug00R1S1XQ1Q!sB-S1YO2!{|%!s+%S1ZQ!sg&!sz$[g00RNS1\g00RjS1]!sf/f1O3pB0000i242HapB0124S1^Q1[Q1\!so'!t1/!sF$_g00SNS1`p,1S!uf$4O1S1aO2S1b!s\%p,1SO2!sh'!s@$c!s4%g00T?S1d!sb%a!yX$!u70eQ1P!tt$HQ1I!s%1!vr&f!s,%gO1S1hO1S1iO2S1jQ1V!t?'i!vU'Q!vP&!sH$k!t93l!u_'!v5%i!v/,!v%'m!v%1k!v%3n!t{-5O1S1oO2S1p!tY-o!tY3!sH$q!tY3r!tY1o!tY5s!tY1q!tY3t!tY%g00T_S1u!y9,v!t\-u!yl1!tb'!sT-w!th3x!th1u!yR3!tn'y!tn1w!tn3z!tn+V:S1{!t@,|!tn-{!tn9!sT-}!tn3~!tn1{!tn:20!tn1}!tn221!x9-6O1S22O2S23!tk,22!te2!sH%4!t_225!t_022!tY56!tY0!sh0!sF$7!tY-gO1S28O2S29!tY-8!tY3!sH$:!tY3;!tY18!tY5<!tY1:!tY3=Q1`p,2ZP!}|%2>!~>'2ZPO2Q!~4'Q1d!sL,!tT3?!#8Y$WRS2@g00X2S2AO1g00X^S2BQ!s3&Y\S2CQ1;f1O2S2Dg00ZXS2EQ1;!sE$[6S2Fg00[ZS2G!s;'\ES2Hg00\dS2IQ2Ig00]DS2Jg00]dS2KQ!sQ&Q2HQ!sG$Q!sB$^HS2L!tc%`9S2MQ1;Q1UO2S2Ng00hbS2Og00_VS2P!sA$3O2S2QO4g00aCS2RO7S2Sg00acS2TQ2IO1Q!t:9Q!t5$Q!s}$`\S2UQ2QO4Q2RO7O8g00bE!s\,JO2S2Vg00bgf0f2g00cYg00d3S2Wg00dSS2XO2g00e3Q!s8$eMf0f2O2Q2XO3dg00f9!u?%f1O3O4S2Yi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y2$!#>S$TQ1Uf0O2S2!#9N%f1!y808f0!#;T$3HS0O2i297__arith!sy$9i2:7__sat65!s7$:i2;!s7&6!s7$;i2<!s7&7!s7$<i2=!s7&8!s7$=i2>!s7&9!s7$>i2?!s7%70!s7$?i2@!s7&1!s7$@i2A!s7&2!s7$Ai2B!s7&3!s7$Bi2C!s7&4!s7$Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7%8!tx%IS2[Q1SQ1ZQ1^Q1_Q1bQ1eQ1jQ1lQ1mQ1nQ1pQ1rQ1sQ1tQ1vQ1xQ1yQ1zQ1|Q1~Q20Q21Q23Q25Q26Q27Q29Q2;Q2<Q2=Q2>Q!|{$Q2@!|d$Q!|l&Q2DQ!|X&Q2F!zg9!z~>g00_3S2\!t$$QQ!|>&!#C+-IQ!#I`3Q!#==$O1O1S2]!#BZ12^O2O3S2_Q!|x$iIS2`!t+$!t%%QO2S2aQ11Q1hO1O3S2b!|D&Q!|~I_Q2UQ!sy&aQ17O3S2c!}/+Q2VQ2Y!wW$!xZ%!xO%7!{^1Gf0Q2^O2S2dQ1k!#@[%Gf1!s;&e!#7^2!{q/!|3$212!xu%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!tc%p,1Sg010VO2S2f!tg$eS2g!z$~!z$_S!x3JN!x3$!z42JO2S2hO3S2i!x>N!#4l&!x/%!sk%j!x+52ZPp,4HZP0!x-~!x-0g00M>S2kg00?ZS2lQ1MQ2l!xD%Q1Kg00CNS2m!#Kh%2n!xJ$i2J1n!uS$J!#3S~!#3Sx!x@4HQ2]O1S2oO2S2pO3Q2OQ!~NS!sy%i!sy'aO2S2qO3!yW$!~VXoO2!~S-Q2j!s{$!~Q8!yK+!~S~!~S7Q1KQ2mQ1M!y1%r!~U%g00g2Q19Q1OO2S2sg00gRQ1MQ!#RE'2tO6Q2kQ!z''g00N]S2uQ1WQ2fQ1KO2S2v!s4$n!#O,$O2!z'%p,5Hd_ZSg00M\!#Cu$2op,1SQ2^O4Q!si%!#Ty%!va$!se%S2w!#4U+!#6<%x!#Do%S2y!s^&2x!tI&z!s4$r!sb'{O2S2|f0Q2w!{S~!{S$p-!#Xf$!{Y4g00Y>!s>$CQ1;f2O2f1g00Z:!zO$O4S2}!{yg!#EC$!#V:%2S2~Q!{v%!#Dd,!{v'g011_S30!#F_812C!s?7f4O6S3!|ZI!s+%~Q2hO3S32Q!|]+!#F>'!|_Di2K4__x!yS%Ki2L4__p!#E3$L!w1,!#<D'oO2f0O2Q2uf3!{H'Gf2!#7T$33!}7$f1!#J|/128!s+$K!s+$Lf0Q2z!}G&1SfAO!#Ca$!}F~!}F%i2M2H!#Mh$Mf0O1Q2y!zi~!ziAQ!zIc!#Aq$~!#6~2!z%9!srG32!sr'31!yKE!yC%!y;62df1!y4$!s3$eQ33O2f3!x{@!#5}'1a!#4:&!y4~!y4;!y-,n2001000010211000!s'$i2N4Hse!#NQ$NQ2|eQ2uQ2vQ2{O2eQ2sQ2tO6O?Q2[Q2gO!#f$9:!#f$$Q!#e{03!s<$;f0O2!#f'93O2O7ei2O1!#a5$O!{#$!#f13f8!#c{/f1f6!t^A8!t^81Q2T!#62%!t\2B!tT$P1z!#io$200021112P0!#38$!#3L$1f1f0O2!#j\/112P!sF'0f0O1f0!ta92!tK$<O1!tG-p,1sO7e!tC2!w\$Q1H!sz$Q!s+$3i2R2m!~C%Ro").
Qed.
Lemma xmem_agree : forall m0 mm, agree_out LF mem m0 -> agree_out LF mem (xmem m0 mm).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##vsp%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000Q19g005<S1;g005\S1<Q19Q1<O1O2S1=O1g012gS1>g013np,2spp,2P0g008OQ1<g009ap,1c!sW%?p,2ZPp,1SO5S1@p,3memf1O3!s|$=Q!sn$56S1AQ1;Q1<Q1<O2S1Bg00F@S1C!s9%!t5$g00CnS1D!uo51:S1E!s4$!uu$!s$04S1FQ1AQ1BQ!st-P0Q1?O4S1G!sB5ZPQ!t3,E!sz+S1HO1S1IO4S1J!s\2g00C1S1K!sd0!sU$LO1O2Q!s\%M!s\2Q!sW2LO1S1NO1S1OO2S1!s>%5O1S1QO4S1R!se71SQ1QO2S1S!sT$!xf$TO4!sQ;!t7%N!uH$!te%g00WRS1UQ1BO1O3S1VO3S1WO3S1XO3S1YO3S1ZO3S1[O3S1\!x0%g00DLS1]f3f0O2O3f1!x;$!x0%!yE%Q1>Q!sU'Q1]f5g00E^S1^Q1=!s[$2O3f0!sW09!s4$!s]19Q!sX$!uA'!sQ%f2f0O4!sj-g015VS1_Q!to-Gnf:g00I0Q1P!{_$J4S1`g00K1S1aQ!s%7g00KP!yQ'S1b!s1,cg00KoS1df0!{?%eO3Q1SQ1`Q1bf3O2S1fQ!tN-f:Q1PQ1ef8g00OQS1g!wC'!}X&hg00P9S1ip,1s!sy%jg00QUS1kg00BSS1lQ1hO2S1mg00B7S1nQ1lQ!sW,Q1kQ1lg00R1S1oQ1h!sB-S1pO2!~0%!s+%S1qQ!sg&!sz$rg00RNS1sg00RjS1t!sf/f1O3pB0000i202HapB0120S1uQ1rQ1s!so'!t1/!sF$vg00SNS1w!zV-x!sT%!~`$2!s`'!s@$y!s4%g00T?S1z!sZ+!u/3{Q1g!tl$D!}E$!s%/!vj&|!s,%}O1S1~O1S20O2S21Q1m!t?&20!vM'Q!vH%!sH%!t9323!uW'!v,$20!v#,!uy&24!uy0!sh0!sF$5!t{-6O1S26O2S27!tY-6!tY3!sH$8!tY39!tY16!tY5:!tY18!tY3;!tY%g00T_S2<!y1+2=!t\-<!yd1!tb'!sT->!th3?!th1<!yJ3!tn'@!tn1>!tn3A!tn+V:S2B!t@,C!tn-B!tn9!sT-D!tn3E!tn1B!tn;F!tn1D!tn3G!x9-7O1S2HO2S2I!tk-H!te3!sH$J!t_3K!t_1H!tY5L!tY1J!tY3M!tY-}O1S2NO2S2O!tY-N!tY3!sH$P!tY3Q!tY1N!tY5R!tY1P!tY3SQ1w!#:T%QO2S2T!~>'2ZPO2Q!~4'Q1z!sL,!tT3UQ1<Q1Ug00X2S2VO1g00X^S2WQ!s3&Y\Q1<f!xM$Xg00ZXS2YQ1<!sB$[6S2Zg00[ZS2[!s;'\ES2\g00\dS2]Q2]g00]DS2^g00]dS2_Q!sQ&Q2\Q!sG$Q!sB$^HS2`!#=V$`9S2a!tf$lO2S2bg00hbS2cg00_V!s>$3O2S2dO4g00aCS2eO7S2fg00acS2gQ2]O1Q!t79Q!t2$Q!sz$`\S2hg00_3S2i!s<$dQ!tF&OO2O3S2jO4Q2eO7O8g00bE!sw,^O2S2kg00bgf0f2g00cYg00d3S2lg00dSS2mO2g00e3Q!s8$eMf0f2O2Q2mO3dg00f!#<O$lf1O3O4S2ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yB$4!sr$kQ1lf0O2S2o!xg'Kf1!uC$S2!#8o04f0!#D;%4HZP0O2i257__arith!t-$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%Eg00M>S2qg00?ZS2rQ1cQ2r!w-$KQ1Pg00CNS2s!#?y$Q2JO2i2F1n!we$FQ1jQ1qQ1uQ1vQ1xQ1{Q21Q23Q24Q25Q27Q29Q2:Q2;Q2=Q2?Q2@Q2AQ2CQ2EQ2FQ2GQ2IQ2KQ2LQ2MQ2OQ2QQ2RQ2SQ2TQ!}z'!}h$Q!}p&Q2XQ!}_&Q2Z!{q9!|0@!{x2!#Ia1|!#Bm'2tO1S2uO2O3Q!}Y$iIS2v!sc$!s`%hO2S2wQ11Q1~O1O3S2x!|e&Q!}bI!tX%j!sv'QO2S2yO3S2zQ2hQ!t:&wQ18O3S2{!}i+Q2kQ2n!x+$!ys%!yh%3!|@1Kf0Q2uO2Q22!#AJ%KQ2p!t4$!#8K2!|C11O!sv%!|,&!s+$!{o&!s+$!{Y&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!yz+Q2sQ1cO1S2|O2S2}!tn$eg00g2S2~Q1:Q1eO2S30g00gRS31Q1cQ!#GL'32O6Q2qQ!zy'g016dS33Q1\!t&%!sN$!v<%Fg017mS34Q1FQ1[!sF$|Q34Q1GQ1Z!s5-JQ1Y!s5-MQ1X!s5%g019<S35Q1PQ1QQ1W!sL&!{o~!{oG!y~@j!ye$!#8B&!yUFn!yU%1OO2S36Q36!yE$!y?,O!s_%!y8~!y8-PQ1PO2e!w$~!w$e!}g%z!w$QQ36!~S%37Q37!w%~!w%C2}!}>&!#A~$eO7O5!s$%Q!|U,|O3eQ30Q32O6O9!#8G~!#8G]f!#6xIb!wv$!#8X'yO3S38!#6_M!#?o1!x3$9!#6R41Sp,3HS0!#6P~!#6P-S3:!#5`&b!#=[,SQ!#=V/!#5`$S3;!#=T~!#=T~!#=T9!#`+$2Q2tO!#`,/S3<!#=[%Q!#=8W38!t<'TO2O3S3=!yT$!#=#V3<!#=#039!s{$!#=#7!yS&!#<}~!#<}7SQ2sQ1bO1S3>O2S3?!#<}$S3@Q!#<{%fO2S3AQ31!#],&3B!#<q+!z7$!#3=%S!#<l1S3CQ!#<j+SQ3>!#<j,!s5+!#<j$!s5+!#<j$!s5+RQ1W!s5'5Q1SQ1TQ1V!s8&!#8r~!#8ra38Q2hQ!#3l'!#<tMQO2S3DQ3D!#8q-1S!#<s~!#<s3SQ1S!#<s~!#<se!}M%3=!#<sRD!}9$S3EQ3E!w$~!w$B3?!}3&1T!#<r1!#<t+SQ3>O3eS3FQ3AQ3B!#<w$!#iA0:!#iA73!s<$<f0O2!#iI&ei2G1!#eL$Gf0O1!#h#/8!#hE+1O2S3Gf6Q!#9R-3;Q!~m+3GO2S3H!~m&!sU$I!~m/3CQ3FQ3HQ3I!u#78!u#81Q2g!s0$!t}-H1oi2I1zn10112H01021112I0!#V&$Hi2J2md!s2$Jf1f0O2i2K1pn200112K01012112I12H!sK$Kf0O1f0!t_32!tI$=O1!tE$!t;2K0!#n2$@!sV-f!sP%i2L1!t#%Li2M2mm!s2$Mi2N2m!#^8$No").
Qed.
Lemma xmem_grows : forall m0 mm x, m0 x <> None -> xmem m0 mm x <> None.
Proof.
  intros m0 mm x H. destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; repeat apply wbytes_grows; exact H.
Qed.
Lemma xmem_msg_some : forall m0 md a, cell s6u_segs (xmem m0 (Some (md, Some a))) (ZP + 48) 8 (msg6_addr a).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##hIp%1p%2p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000g005\S1;Q1;g01:Jg007CS1<g00Gnf2g00I0g00C1S1=p,2ZPg00CnS1>!tZ21:S1?Q!t]%!s$'S1@O2S1A!tT$J4S1Bg00K1S1CQ!s%7g00KP!sb,D!s1,Eg00KoS1Ff0O1O2O3Q1AQ1EQ!s7%Q1=p,1SQ1>!uU$S1GO2S1HQ1BQ1Df1O2S1Ig01;XQ1<f2!sa0g00OQS1JQ!uF&!vl&Kg00P9S1Lp,1sO!sh$Mg00QUS1Ng00BSS1OQ1KO2S1Pg00B7S1QQ1OQ!sW,Q1NQ1Og00R1S1RQ1K!sB-S1SO2!wD%!s+%S1TQ!sg&!sz$Ug00RNS1Vg00RjS1W!sf/f1O3pB0000i202HapB0120S1XQ1UQ1V!so'!t1/!sF$Yg00SNS1Z!vJ%!vB$[!sT%p,1SO2!s`'!s@$\!s4%g00T?S1]!sZ+!u/3^Q1J!tl$>Q1?!s%1!vj&_!s,%`O1S1aO1S1bO2S1cQ1P!t?'b!vM'Q!vH&!sH$d!t93e!uW'!v,%b!v#,!uy'f!uy1d!uy3g!t{-!|3$hO2S1i!tY-h!tY3!sH$j!tY3k!tY1h!tY5l!tY1j!tY3m!tY%g00T_S1n!y1,o!t\-n!yd1!tb'!sT-p!th3q!th1n!yJ3!tn'r!tn1p!tn3s!tn+V:S1t!t@,u!tn-t!tn9!sT-v!tn3w!tn1t!tn;x!tn1v!tn3y!x9-7O1S1zO2S1{!tk-z!te3!sH$|!t_3}!t_1z!tY5~!tY1|!tY220!tY-`O1S21O2S22!tY,2!v@3!sH%3!tY224!tY02!v4525!tY0!sh0!sF$6Q1Zp,2ZP!}|%27!~>'2ZPO2Q!~4'Q1]!sL,!tT38Q1;g00WRS29g00X2S2:O1g00X^S2;Q!s3&Y\S2<Q1;f!uA$=g00ZXS2>Q1;!sE$[6S2?g00[ZS2@!s;'\ES2Ag00\dS2BQ2Bg00]DS2Cg00]dS2DQ!sQ&Q2AQ!sG$Q!sB$^HS2E!tc%`9S2FQ1;Q1OO2S2Gg00hbS2Hg00_VS2I!sA$3O2S2JO4g00aCS2KO7S2Lg00acS2MQ2BO1Q!t:9Q!t5$Q!s}$`\S2Ng00_3S2O!s<$JQ!tI&@O2O3S2PO4Q2KO7O8g00bE!sw,CO2S2Qg00bgf0f2g00cYg00d3S2Rg00dSS2SO2g00e3Q!s8$eMf0f2O2Q2SO3dg00f9!uZ%f1O3O4S2Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yM$4!sr$NQ1Of0O2S2U!xr'=f1!uC$S2V!y^04f0!y4$p,4HZP0O2i257__arith!t-$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%ES2WQ1MQ1TQ1XQ1YQ1[Q1^Q1cQ1eQ1fQ1gQ1iQ1kQ1lQ1mQ1oQ1qQ1rQ1sQ1uQ1wQ1xQ1yQ1{Q1}Q1~Q20Q22Q24Q25Q26Q27Q!}K$Q29!}4$Q!}<&Q2=Q!}$&Q2?!{79!{N@!{>2!#CX/Q!#=N$O1O1S2XO1S2Y!{]%ZQ!|}$iIS2[!sf$!sc%KO2S2\Q11Q1aO1O3S2]!|-&Q!}'I!t[%P!sv'GO2S2^O3S2_Q2NQ!t:&\Q18O3S2`!}2+Q2QQ2T!wM$!y<%!y1%3!{a1=f0Q2YO2S2aQ1d!#@y%=Q2V!t7&b!#7}2!{j11O!s|%!{T&!s+$!{>&!s+$!{$&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!tf&1Ag00CNS2cQ1EO1O2S2d!tp$eS2eO7Q2WQ2e!z0~!z0_L!x^JG!xE$!zA+!xY$f!xEN!#4v1!x5$g!x251Sp,3HS0!x0~!x00g00M>S2hg00?ZS2iQ1DQ2i!xF'HQ2c!#L1$S2j!x@$i2F1n!uL$F!#3I~!#3I~!#3I9?!s/&2X!#Ow+!#3U$kO2S2lO3Q2HQ!#3,Xf!t?-4O1S2mO2S2nO3!yk$!~|XkO2!~y0gQ2mO2!~v8!yj&!~t~!~t9HQ2cQ1D!yU%o!~o%g00g2Q1:Q1IO2S2pg00gR!#RU&2qO6Q2hQ!zE'g00N]S2rQ1QQ2dQ1HO2S2s!s4$jQ1A!#D:$012Fp,5Hd_ZSg00M\!#DY$2Yp,1SQ2kO4Q!sh%!#Uf%Q2YO2!#PP$S2t!s?'!sQ%2!#EP%S2uQ2rQ!t:&o!t:&S2vf0Q2t!{_~!{_$p-0!xY$!{e4g00Y>!s>$<Q1;f2O2f1g00Z:!z=$O4S2w!|,aZ!zN$!#Em$!#V\%2S2x!{Y2g011_S2y!t/V_!#6D,x!#6D%z!t,&g012C!sc7f4O6S2{!|/Ei2G4__x!y'%Gi2H4__p!#E+$H!vs,1QQ2af1O2!y-&2bQ1=f2!#7:%|O2f!#Kn04!s+$G!s+$Hf0!{D-!}#$A!yd%!yP$fAO!#CO$!|r~!|r%i2I1H!uP$If0O1Q2u!zT~!zTAQ!z4c!x}+l!#5g%J!#6b3!z&:{!t$HzQ!#6i'!#Ls'!ybD!yZ%!yR61=f1Q2kO2f0!yY$f3!#7%&|!y$%2V!#Q[/!yW<A!z0$Q1H!yW~!yW=!yR,n2001000010211000!s'$i2J4Hse!#No$JQ2veQ2pQ2qO6O=g01<eQ1<g00DLf2g00E^S2}g005<!vD$9!#4?$2g00F@!s8-f1Q2}Q1;f0O2O4O2O!#cd0O5ei2K1!#aY$Ki2L2md!s2$Li2M2m!#VU$Mo").
Qed.
Lemma xmem_msg_keep : forall m0 mm v, match mm with Some (_, Some _) => False | _ => True end ->
  cell s6u_segs m0 (ZP + 48) 8 v -> cell s6u_segs (xmem m0 mm) (ZP + 48) 8 v.
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##p1p%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000Q19g005<S1;g005\S1<Q19Q1<O1O2S1=O1Q!s8&=p-0f1Q1;Q!sI,p-0f0!s3%!s1$g01=gS1>g00RNS1?i202y1i212y2n10112000021012100S1@i221yi232y0n2001122000120123120S1AQ1?i242mm!sf%4!sf'200g01<eS1Bg007CS1Cf3g00C1S1Dp,2ZPg00CnS1E!vT21:S1FQ!vW%!s$'S1GO2S1Hg00K1S1IQ!s%7g00KP!sX,J!s1,Kf1O5!vC%!vI,0Q!u3$!u,5Q1BQ1Cg00DLS1Lf6f1O2Q1HQ1Kf4O5i253HmmpB1125f3!sy$!w9/!s|$BQ1CQ1Lf8g00E^S1MQ1=f1O2!so+6O5!sh&0!sb09!s4$@!sh,<Q!sc$g00F@S1N!sS-f3f1O4!sz-:!sz2>!s%$!uB&GnS1OQ1Of>g00I0S1PQ1H!z=$J4S1QQ1Kg00Kof2O1O2O3Q1PQ1Dp,1SQ1E!zT$S1RO2S1SO1Q1QQ1Jf5!sN%!tI$<O5f0n0100001!v`'Q1Lf=!u5%Q!u014!s<$<!v0$!u8/;O5epB0125i261a!s1$6f0O1Q1?g01:JQ1Cf;!sS&9Q1S!tY&2O2S1Tf7g00OQS1UQ!yk&!}3&Vg00P9S1Wp,1s!|F%Xg00QUS1Yg00BSS1ZQ1VO2S1[g00B7S1\Q1ZQ!sW,Q1YQ1Zg00R1S1]Q1V!sB-S1^O2!}c%!s+%S1_Q!sg&!sz$`!u4$0RjS1a!sa/f1O3pB0000i272H!ue%7S1bQ!sY$!sj'!t+/!sF$cg00SNS1d!we%!w]$e!sT%p,1SO2!s`'!s@$f!s4%g00T?S1g!sZ+!u&3hQ1U!tl$EQ1F!s%1!ve&i!s,%jO1S1kO1S1lO2S1mQ1[!t?'l!vH'Q!vC&!sH$n!t93o!uW'!v,%l!v#,!uy'p!uy1n!uy3q!t{-6O1S1rO2S1s!tY-r!tY3!sH$t!tY3u!tY1r!tY5v!tY1t!tY3w!tY%g00T_S1x!y+,y!t\-x!y_1!tb'!sT-z!th3{!th1x!yJ3!tn'|!tn1z!tn3}!tn+V:S1~!t@+20!tn-~!tn9!sT-1!tn222!tn1~!tn:23!tn0!sn0!sF$4!x9-7O1S25O2S26!tk,25!te2!sH%7!t_38!t_025!tY59!tY17!tY3:!tY-jO1S2;O2S2<!tY-;!tY3!sH$=!tY3>!tY1;!tY5?!tY1=!tY3@Q1dp,2ZP!}|%2A!~>'2ZPO2Q!~4'Q1g!sL,!tT3BQ1<g00WRS2Cg00X2S2DO1g00X^S2EQ!s3&Y\S2F!#73%S2Gg00ZXS2HQ1<!sE$[6S2Ig00[ZS2J!s;'\ES2Kg00\dS2LQ2Lg00]DS2Mg00]dS2NQ!sQ&Q2KQ!sG$Q!sB$^HS2O!tc%`9S2PQ1<Q1ZO2S2Qg00hbS2Rg00_VS2S!sA$3O2S2TO4g00aCS2UO7S2Vg00acS2WQ2LO1Q!t:9Q!t5$Q!s}$`\S2Xg00_3S2Y!s<$TQ!tI&GO2O3S2ZO4Q2UO7O8g00bE!sw,MO2S2[g00bgf0f2g00cYg00d3S2\g00dSS2]O2g00e3Q!s8$eMf0f2O2Q2]O3dg00f!#=f$Zf1O3O4S2^i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yM$!#?L$YQ1Zf0O2S2!#9\'Df1!uC$S2`!y^0;f0!y4$p,4HZP0O2i2<7__arith!t-$<i2=7__sat65!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%70!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&3!s7$Ei2F!s7&4!s7$Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7%8!tx%LQ1XQ1_Q1bQ1cQ1eQ1hQ1mQ1oQ1pQ1qQ1sQ1uQ1vQ1wQ1yQ1{Q1|Q1}Q20Q22Q23Q24Q26Q28Q29Q2:Q2<Q2>Q2?Q2@Q2AQ!}H$Q2C!}1$Q!}9&Q2GQ!|}&Q2I!{49!{K@!{;2!#Gu/Q!#=K$O1O1S2aO1S2b!{Z%cQ!|z$iIS2d!sf$!sc%VO2S2eQ11Q1kO1O3S2f!|'&Q!}$I!t[%Z!sv'RO2S2gO3S2hQ2XQ!t:&eQ18O3S2i!}/+Q2[Q2^!wJ$!wr%!wg%:!{^1Df0Q2bO2S2jQ1n!#@v%DQ2`!t7&k!#7z2!{g11O!z+%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!tf&1Hg00CNS2lQ1K!#<4$m!tp$e!y}~!y}_V!xSJQ!x:$!z6+!xN$n!x:N!#4h1!x&$o!x#51Sp,3HS0!w}~!w}0g00M>S2pg00?ZS2qQ1JQ2q!x;'SQ2lf0!x5%r!x5$i2M1n!uL$M!#3>~!#3>~!#3>9F!s/&2a!#T1+!#3J$sO2S2tO3Q2RQ!~zYn!t?-4O1S2uO2S2vO3!yk$!~qXsO2!~n0oQ2uO2!~k8!yj&!~i~!~i9SQ2lQ1J!yU%w!~d%g00g2Q1:Q1TO2S2xg00gR!#R,&2yO6Q2pQ!zE'g00N]S2zQ1\Q2mQ1SO2S2{!s4$rQ1H!#D+$012Mp,5Hd_ZSg00M\!#DK$2bp,1SQ2sO4Q!sh%!#Yx%Q2bO2!#PB$S2|!s?'!sQ%2!#EB%S2}Q2zQ!t:&w!t:&S2~f0Q2|!{_~!{_$p-!#Wr$!{e4g00Y>!s>$FQ1<f2O2f1g00Z:!z=$O4S30!|,ac!zN$!#E_$!#VI%2S31!{Y2g011_S32!t/Vh!#6D+31!#6D$33!t,&g012C!sc7f4O6S34!|/Ei2N4__x!y'%Ni2O4__p!#Dv$O!vs,1\Q2jf1O2!y-&2kQ1Df2!#7:$35O2f3!|R1!s+$N!s+$Of0!{D-uO2!y1$!|q%2ZPfAO!#CA$!|r~!|r%i2P2H!#Mp$Pf0O1Q2}!zU~!zUAQ!z5c!x~+t!#5h%T!#6c2!z':34!t$H3Q!#6j'!#Lf'!ycD!y[%!yS61Df1Q2sO2f0!yZ$f3!y%&35!#7&%`!#QN/!yX<H!z1$Q1S!yX~!yX=!yR,n20!#cL&211000!s'$i2Q4Hse!#Nb$QQ2~eQ2xQ2yO6O=!#cr+;!#cr72Q2W!#4B%!#cp,9!#cp,R1oi2S1z!#hX$R!tI%12S0!}e%Ri2T2md!s2$Tf1f0O2i2U1p!#kV%U01012112S12R!sK$U!#d`%f1!tj,5!tT$=O!#iA+3!tP+!tF2U00f1O1i2V1H!sG$V!tw'W1v!s1$W!s+$4i2X2m!}-%Xo").
Qed.

(* [comment removed for export] *)
Local Notation EXM m fin fout hold bits := (exit_mem6 m ZP S I0 P0 (x_last X) (x_end X) fin fout hold bits).

Lemma exit_out : forall m g fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits ->
  cells s6u_segs m P0 1 1 ON g -> cells s6u_segs (EXM m fin fout hold bits) P0 1 1 ON g.
Proof.
  intros m g fin fout hold bits Hfo Hfi Hb H. unfold exit_mem6.
  (*     (G06): the six writes against the output cells read only these ranges and separations; the original as fallback *)
  first [ solve [ clear - H Hfo Hfi Hb HZP0 HZP1 HS0 HS1 HP0 HP1 HON Hd_PZ Hd_PS; do 6 cso; exact H ] | do 6 cso; exact H ].
Qed.
Lemma exit_scalars : forall m s1 fin fout hold bits, 0 <= bits ->
  isl_scalars_w s6u_segs LFX DFX m S P0 s1 ->
  isl_scalars_w s6u_segs LFX DFX (EXM m fin fout hold bits) S P0 (iset_bits (iset_hold s1 (hold mod 2 ^ (bits mod 8))) (bits mod 8)).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$Zip%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g00k;g005\S1:Q!s%'g00B7S1;g00BSS1<f0O2g00ilS1=g007CS1>p,3LFXp,3DFXf6p,1Sp,2P0f5O7g01>DQ!sI1g00GnS1?Q!s%-f7g00I0S1@p,2ZP!ty$J4S1Ag00K1S1BQ!s%7g00KPO1!s$%S1C!s1,Dg00C1S1Ep,2I0g01?SS1Ff5g01@0f2g00CnS1G!u|$S1HO2O2S1IO2S1JO2S1KO3S1LQ1@Q!sh$ZPQ1G!w3/1:S1MQ!w6%!t?%NO1S1OO2S1PO1Q1AQ1D!sb%P0f4O2S1QO2S1RO3S1S!s~0HO2S1T!sZ&Cg01@MS1UQ1E!tA$M!tA$!t6&Q1Fg01A^g00<Dp,1sp,1cp,1rO3S1VO1S1WQ1IO2O2O1S1XO2S1YO3S1Z!u?3!y'$[O2S1\!tG'Q!tB37!tB/C4Q!t/%]f4!t-'^O2S1_O3S1`!t-'1S!vF-N!v;&2!v-'g00T?S1af3g00R1S1b!sT'!zv&cQ1af2!v1&d!wZ%eO2O3!yi+g01DIf6Q1eO2S1fQ1dg01Ec!yw2Q1`!zC,6Q1eg00oDS1g!sN4Z!sN0\Q1_Q!sL6S!sL0TQ1Y!sL7L!sL0PQ1R!sL5f7!sK-!wV&Kf0g00OQS1hQ1cg00P9S1ip,1sO1O2S1jg00QUS1kQ1<Q1cO2S1lQ1;!s4$!sM+Q!sE&bQ1c!s=-S1mO2!~=%!s+%S1n!sb'!sp$og00RNS1pg00RjS1q!sf/f1O3pB0000i202HapB0120S1rQ1oQ1p!so'!t1/!sF$sg00SNS1t!y$%!x=$u!sT%p,1SO2!s`'!s@$v!s4'a!sU+!u&3wQ!v:$!z\'!s%/!yQ&x!s,%yO1S1zO1S1{O2S1|Q!vI,{!vC3!sH$}!t93~!uR'!v$%{!uz,!ut&20!ut1}!ut221!t{'[O2S22!tQ-[!tQ3!sH$3!tQ224!tQ1[!tQ55!tQ0!sh0!sF$6Q!yb'T_S27!x|+28!t\,!s=,!tb0!sT/9!th3:!th0!sQ'!tn5;!tn19!tn3<!tn+V:S2=!t@,>!tn-=!tn9!sT-?!tn3@!tn1=!tn;A!tn1?!tn3B!z--7O1S2CO2S2D!tk-C!te3!sH$E!t_3F!t_1C!tY5G!tY1E!tY3H!tY-yO1S2IO2S2J!tY-I!tY3!sH$K!tY3L!tY1I!tY5M!tY1K!tY3NQ1t!#:S,2O!~1'2ZPO2Q!~#0!sL'!tT3P!#?9$WRS2Qg00X2S2RO1g00X^S2SQ!s3&Y\S2TQ1:f!xU$Ug00ZXS2VQ1:!sE$[6S2Wg00[ZS2X!s;'\ES2Yg00\dS2ZQ2Zg00]DS2[g00]dS2\Q!sQ&Q2YQ!sG$Q!sB$^HS2]!tc%`9S2^Q1:Q1<O2S2_g00hbS2`g00_VS2a!sA$3O2S2bO4g00aCS2cO7S2dg00acS2eQ2ZO1Q!t:9Q!t5$Q!s}$`\S2fQ2bO4Q2cO7O8g00bE!s\,!~v$gg00bgf!#@<$cYg00d3S2hg00dSS2iO2g00e3Q!s8$eMf0f2O2Q2iO3dg00f9!u?%f1O3O4S2ji214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!y2$4S2k!su$kQ!#D/$S2!z<&f1!y;04S2mf0!#;%$3HS0O2i257__arith!t#$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%ES2nQ1jQ1nQ1rQ1sQ1uQ1wQ1|Q1~Q20Q21Q22Q24Q25Q26Q28Q2:Q2;Q2<Q2>Q2@Q2AQ2BQ2DQ2FQ2GQ2HQ2JQ2LQ2MQ2NQ2OQ!}%$Q2Q!|j$Q!|r&Q2UQ!|^&Q2W!zm9!{+>g00_3S2o!t$$bQ!|D&!#GH+!#Dr&!s%2x!#GU'2p!s1'!s7'qO2O3S2rQ!|~$iIS2s!t+$!t%%cO2S2tQ11Q1zO1O3S2u!|J&Q!}+IrQ2fQ!sy&tQ18O3S2v!}5+Q2gQ2j!wW$!yF%!y;%3!{d%!{a'Ef0Q2qO2S2wQ1}!#@T%Ef1!s;&x!#7d24!{q-!|6$212!{[&!s+$!{E&!s+$!{/&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!tc%p,1Sg010VO2S2y!tg$eS2z!z$~!z$%2kQ!~`%2ZPp,4HZP0O2S2{!tj$!ur~!ur%g00M>S2|g00?ZS2}Q1DQ2}!v0'2ZPg00CNS2~f0O1O2S30!v8$i2F1n!xY$F!}A~!}AzQ!}<52pO1S3!uW$2O3Q2`Q!|<+S33!|?J!s|2HO2S34O3S35!|X$!|JW31O2!|G$S36!|J+!t$%7!|J8!y[+!uB$!yC%!|O~!|O12ZPQ2~Q1DO1S39O2S3:!|V%g00g2S3;Q19Q1KO2S3<g00gRS3=Q1DQ1JO2S3>O6Q2|Q!zB'g00N]S3?Q1;Q2y!#Ah%S3@Q1;Q30!#M'$O2!zB%p,5Hd_ZSg00M\!tV%31p,1SQ2qO4S3AQ!sn%!ts'31O2!sh%S3B!~],!#4D$3C!t;+DQ3?Q3D!tA$:!sW'EO2S3Ff0Q3B!{b~!{b$p-0!x|$!{h4g00Y>!s>$TQ1:f2O2f1g00Z:!z[$O4S3G!|0g!#CF$!#Vl%2S3HQ!|,%!#Bg,S3I!|,'g011_S3J!#De812C!s?7f4O6S3K!t]G3HQ!|^%L!tP0!|`Ei2G4__x!yC%Gi2H4__p!#C-$H!w%,!|m'31O2f0O2S3MQ3?f3!s?&!#Y[%3Nf1!#Hr/124!s+$G!s+$Hf0Q3D!}>&1SfAO!#AQ$!}:~!}:%i2I2H!#K^$If0O1!zu$!z\~!z\?Q!z<crQ2fQ3H!yy+O!#7$'!yt9Q3OQ3K!xwE!xo%!xg62wf!{G$P!#3/%2x!|b$3!xV@1;Q1T!~t%!x_~!x_;!xY,n20010!s#$211000!s'$i2J4Hse!#Kr$JQ3FeQ3?Q3@Q3EO2eQ3<Q3>O6O?Q2nQ!#@u~!#@u%!#=\Xd!#<iI_!~p$!#<o1OO2S3QO3S3R!#<iM!#Nf&!#<Z%!sk$S!xv1Q!#B|~!#B|-!#;V-!#45$Q1PQ!#Bk+T!#>B%!#Bf~!#Bf`!#AsP3RQ34!#9W%!#AeN!#AS&Q3!#d;$!#AQ3Q!#AA~!#AA4Q1PQ!#A7$U!#A7$Q!#A2%RO2S3VQ!#A,%QO2S3W!#A,0!#4/&yQ1PO2S3XQ1;Q3T!#@~8Q!#@h$3BQ!#@9$1;Q3C!s_&Y!s4$U!#@D&ZO2S3[!#@D~!#@DD!#8fE!#?4+!#89;!#>jG!#>p+!~_$\!yn,!#>uL!#8|8!#>T/!#>W%OO2S3]!z9$!#>\DY!#8{~!#8{C!#>V~!#>Ve!#>%D!#>xF\!#X8&!#>S\!#>I,Q3]!#>JG!~U$1H!#Jy&!#>R~!#>RL1!#>R-!sL$JQ3[!#>J$XQ3ZO2eQ3VQ3W!#>J~!#>J~!#>J835!#>1V37!#>#~!#>#EC!#>#,T!#>#,^!#>#~!#>#~!#>#:5!#d0,4O1S3_O2S3`!#>:_7Q3_!#>:~!#>:JTQ2~Q1CO1S3aO2S3b!#>B0YO2S3cQ3=Q1CQ1XO2S3d!#>B+C!#>B0TO2S3eQ1;Q3^!#>BO!s_$f!s4$b!#>B&gO2S3h!#>B~!#>B~!#>BS3LQ!yh+!#>4p3N!z%$!#>&Df!#>&~!#>&~!#>&~!#>&pL!#>&qN!#>&JT!xr$!#>&~!#>&gh!#>&$eQ3gO2eQ3cQ3d!#UN~!#UN~!#UNH[O2S3iO3S3j!#UN\!sk$k!#>M~!#>MQ\!#>M,l!#>M~!#>M~!#>M:jQ!#>:ak!#>:~!#>:M\Q!#>2$m!#>20_O2S3n!#>2&^O2S3o!#>2;\O2S3pQ1;Q3l!#>2O!s_$q!s4$m!#>2&rO2S3s!#UN~!#UN~!#UN]!~_$t!#>@z!#UN$[O2S3u!#>JIq!#>J~!#>J~!#>J~!#>Jpt!#>Jqu!#>JJ\!#>J~!#>Jls!#>J$pQ3rO2eQ3nQ3o!#>J+O;!s-+1=!$V?31G2f7!uR+p,2I0p,2P0Q1WQ1]f5f4f3f2O;p!$PG,H>Q1fQ1dO2O7ei2K1H!tx$Ki2L2Hb!s2$Li2M4bits!s4$Mi2N4hold!s4$Ni2O4fout!s4$Oi2P3fi!$,M$Pi2Q2s!#wj$Qi2R1m!s1$Ro").
Qed.
Lemma exit_zs : forall m fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits / 8 <= fin ->
  cell s6u_segs (EXM m fin fout hold bits) (ZP + 0) 8 (I0 + (fin - bits / 8))
  /\ cell s6u_segs (EXM m fin fout hold bits) (ZP + 8) 4 (wrap32 (5 + (x_last X - (fin - bits / 8))))
  /\ cell s6u_segs (EXM m fin fout hold bits) (ZP + 24) 8 (P0 + fout)
  /\ cell s6u_segs (EXM m fin fout hold bits) (ZP + 32) 4 (wrap32 (257 + (x_end X - fout))).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#%}]p%1p%2p%3p%4p%5p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000S1:g005\S1;Q!s%'g00A\S1<g00B7S1=g00BSS1>f2O2Q1=f2g008OS1?!sR%9ap,1cO1O2O!sG$<Q1=Q1>f4!sT%4Q!sO&1IX!sO8g01@0S1@!s~$CnS1A!tu$S1BO2S1C!sl$Q1Cf5O2O2g00M>S1DQ1;p,2ZP!u$$<g01<eS1Eg007CS1Fg00GnS1GQ!s%1f8g00I0S1H!sb$!v9$J4S1Ig00K1S1JQ!s%7g00KPO1!s$%S1K!s1,Lg00C1S1Mp,2I0g01?SS1Nf7Q1@f4Q1BO2O2S1OO2S1PO2O3S1QQ1HQ!sV$ZPQ1A!x9/1:S1RQ!x<'S!s,%TO1S1UO2S1VO1S1WQ1IQ1L!sh%P0f6O2S1XO2O3!s~0!vW$YO1S1Z!sW$Kg01@MS1[Q1M!tD$R!tD$3!u>'\Q1Ng01A^g00<Dp,1sp,1cp,1rO3S1]O1S1^Q1O!w~$1S1_!t?4AQ!z1%`O2S1aO1S1b!tG%Q!tB37!tB'c!tB%C4Q!t/%df6!t-'e!t-/1S!vF-T!sd'fO2S1gO1S1h!v1%g00T?S1if5g00R1S1j!s]'!vo&kQ1i!w[&S1l!zA%!t4:2!t{$S!xV'O1S1mO2S1nO1S1o!uO'l!x@%pf0!wX$PO5!{8$EQ1FQ1pQ1Y!sL$_!s=3V!sT$XO5!s:-a!sQ$eO!{H$O2i201zpB0120g01K1S1q!sS'!{847Q!{3+!y2/I0Q1Nf6Q1@f3!zG+rO2S1s!u,%tQ!yc45O2S1uO2S1vO3S1wQ!yT'!x3'\Q1NQ1^Q1r!wp'xO2S1yO3S1zQ!xa3c!sT$d!}m%O1S1{O2S1|O3S1}Q!w}'!w[&jQ!wf%!tz%S1~!u#$20O2S21O3S22Q!w?,~O2S23O3S24!z=&LQ1s!w-/24!wE'xO5S2!s@2!wH%uO5S26!s=-!wK%{O5S27O2S28O2g01:JS29!sI$2!t;-Q1nQ23Q!s@%1}!s@0gQ21!s@'z!s@0aQ1|!s@'w!s@0YQ1y!s@'t!s@0VQ1vg00e3S2:Q1;!}%,>O2S2!#5Z$O3g01KLS2<Q1:!#7:$?ZS2=Q1;p-0i211vpB1121i221w!s1$2S2>i231a!s4$3S2?Q2:Q1:O1S2@g01LGS2AQ1;Q2>!s?$;O1Q2AQ!sz'!su%Q2:Q2=!s@%!s=$!sQ'g01Lnp-0!s%%g01MLS2BO4S2CO4S2DO4S2EO4S2F!wF%O1Q2<g00X^S2Gg01MjS2HO1Q1:Q2?!#:F%2I!t=$GQ2H!}I$2J!tE$:Q2?Q2@Q2FO4S2KQ1Eg01Ni!sO'Q2I!sf'L!u7$!s=+Q2JQ2KO4S2Mg01OVQ2LQ!s1$PLS2N!sO0KQ2N!t8'F!s2$!v6%EQ2N!v14D!sG%!v+$Cg01QC!s1$Bg01R4O3O4!s$+3Q1EO4Q1Fg01ReS2O!tC+1FO2O8Q1QQ2O!xA$QO!z<&2;g01SQ!tP$!w2+T<!wg&!x}%f0O6!yU$LQ2O!tn$LO2Q1PQ1P!sv$;Q1PO2OAi245lemmapB0124g01TkS2P!#3T'!#<R0!#4-$Q!#5D+!#4O';XS2QQ1Ff7!zx-g00OQS2RQ1kg00P9S2Sp,1sO1O2S2Tg00QUS2UQ1>Q1kO2S2V!#>J$Q!sM,Q!sE&!~z$!sd/WO2!xB%!xH'X!sb&!sp%Yg00RNS2Zg00RjS2[!sf/f1O3pB0000i252H!uq%5S2\Q2YQ2Z!tS'!t1/!sF$]g01ULS2^f5!#4Q$2_!#@t%5!#@-%>!s>&`!s4'@f7!#6x%!t|1ag00SNS2b!#9l$!s[$c!s[%p,1SO2Q!sj,i!sJ+!sl3dQ!vz$!#<H&!s%/!#;7$2e!s,%fO1S2gO1S2hO2S2iQ!w1,h!w'3!sH$j!t93k!v:&!vh&h!vb,!v\'l!v\1j!v\3m!t{'`O2S2n!tQ,1`!tQ2!sH%o!tQ3p!tQ01`!tQ5q!tQ1o!tQ3rQ!zJ'T_S2s!yd,t!v/-s!z:9!sT-u!th3v!v;1s!y}3!tn'w!tn1u!tn3x!tn+V:S2y!t@,z!tn-y!tn9!sT-{!tn3|!tn1y!tn;}!tn1{!tn3~!z--7O1S30O2S31!tk,30!te2!sH%!zw333!t_030!tY434!tY0!sh0!sF$5!tY,!{D$36O2S37!tY-6!tY3!sH$8!tY39!tY16!tY5:!tY18!tY3;Q2b!#HB,3!#L@%!#6A$!~#2!sL'!tT3=!#=H$WRS3>g00X2S3?O1Q2GQ3?O1g00Y\S3@Q1;f1O2S3Ag00ZXS3B!#8L%0[6S3Cg00[ZS3D!s;'\ES3Eg00\dS3FQ3Fg00]DS3Gg00]dS3HQ!sQ&Q3EQ!sG$Q!sB$^HS3I!t^%`9S3JQ1;!#?P$3Kg00hbS3Lg00_VS3M!sA$3O2S3NO4g00aCS3OO7S3Pg00acS3QQ3FO1Q!t:9Q!t5$Q!s}$`\S3RQ3NO4Q3OO7O8g00bE!s\,GO2S3Sg00bgf0f2g00cYg00d3S3Tg00dSS3UO2Q2:Q!s6$eMf0f2O2Q3UO3dg00f9!u=%f1O3O4S3Vi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y'$!sr$!yr$f!{F$W!xP%f1!y109f0!x_$p,4HZP!sO$Xi2:7__arith!s~$:i2;7__sat65!s7$;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%70!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&4!s7$Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7%8!tx%Ji2K!s7&!tx%KS3YQ2TQ2XQ2\Q2]Q2_Q2aQ2cQ2dQ2iQ2kQ2lQ2mQ2nQ2pQ2qQ2rQ2tQ2vQ2wQ2xQ2zQ2|Q2}Q2~Q31Q33Q34Q35Q37Q39Q3:Q3;Q3<Q!}8$Q3>Q!}-/Q3AQ!|r&Q3C!{%9!{@>g00_3S3Z!t$$NQ!|X&!#Pp-2Q!#=8$O1O1S3[O1S3\O2O3S3]Q!|t$iIS3^!sf$!sc%kO2S3_Q11Q2gO1O3S3`!|@&S3aQ!|}I!t^2BO2S3bO3S3cQ3RQ!t=&_Q18O3S3d!}G+Q3SQ3V!w[$!x^%!xS%8!{x1Mf0Q3\O2S3eQ2jO2S3f!|'$Mf1!t9&g!#7t2!|611O2S3!|'&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!tn%!tQ$g00CNS3iQ1LO1S3!u6$k!t~$eS3lO7Q2;Q!#GC'O6O2Q3YQ3l!z_~!z_eP!y,JK!xl$!y32U!zL%m!xtN!#5d&!xb&UO2S3n!x_1Q3X!s\$!xO~!xO/S3oQ1D!#Ls$!s+$=Q1MQ1VQ3if0O!z/$p!xS$i2L1n!u@$L!xA~!xAe!~HQmQ!~=%q!xO$!~/O!}r'Q3n!}s&r!}s4Q!}c~!}c<!x'$!}T$s!}T'tg00g2S3uQ19Q1vO2S3vg00gRS3w!#[2%2S3xO6!xy/g00N]S3yQ1=Q3kQ1VO2S3z!s4$p!#CF%O2!y#~!y#Rg011_S3{!#:$SQ!#8&%!}~'!sSB!y@%!#Bj'7!y@Fy!#84%0!y?&|!s3&!~]$}!#R}%MQ3}!sF&~f0!#G+%!#8O+O!#>1$!y`~!y`03yQ!xZ&s!xZ+eQ3vQ3xO6O=!#8%~!#8%~!#8%;c!#7kV3g!#7a~!#7aD40!}f'K!#7a,Y!#7a+41!#4A%!#7\~!#7\~!#7\9c!#D^,4O1S42O2S43O3S44!#7o]gQ!so%5!#7o~!#7oNYQ3iQ1KO1S46O2S47!#7w%48Q!#7r%yO2S49Q3w!#l;%2S4:O6S4;!y00!#7k+YO2S4<Q1=Q41!#7k~!#7kYQ!#7f]c!#7fG!y7&!#7fT3|Q3|!#7R+|!yB&=!#7R~!#7RK!xA&7!#7R,49Q4:!#7R~!#7R~!#7R?!#HU1`O2O3S4>!#HU\`O2S4?!#7r~!#7rE@!#7r6a!#7r,A!#7r~!#7r~!#7r?4>Q!#7_$B!#7_\4?!}C&C!#7_~!#7_NaQ!#7W$D!#7W&E!#7W&|O2S4F!#7W&{O2S4GO6S4H!#7W9aO2S4I!~<$A!#7W~!#7W~!#7W8!}h+!#7WAB!#7W\!#H5$!~=$J!#7a'4J!yD&K!#7a~!#7aL!xK%D!#7a-FQ4G!#7a~!#7a~!#7aNfO2S4LO3S4M!#7d\!sk$N!#^t41Sp,3HS0O2S4O!sj$!#7r~!#7r/P!#YI6g!#7r,Q!#7r~!#7rn!#d[N!$8,1!s/$3[!$83+O1O1S4RO2S4SO3Q3LQ!#ew+4T!#9'OMQ3bO3!#9$S!#e[&4RO2!#eX$4U!~t'NQ1BO2!#eV7!y`&!x$$!t-%!#9E~!#9E5g!#Zo$4W!#9E$!#9B%2!t_$XQ!#Zb$2!{O$YO6S4Z!z=0!#9B+gO2S4[Q1=Q4Q!#9B1p,5Hd_ZSg00M\!#w1$3\p,1SQ4RO4S4\!#Wl'!sC'O2!$&k$S4]!s?'!sT%!$0W$O2S4^Q3yQ!t?&W!t?+S4_f0Q4]!{^1^f8!#XL$4!#xa%f8!#xn/@f:!#xk64!|;xp-0!{8$!|A4g00Y>!s>$@Q1;f2O2f1g00Z!$30$O4S4b!|aa]!{:$!#y2$!$B9%2S4!#LI&S4d!|5,!#M@\!|R%cQ!#6y$e!t'&g012!u%8f4O6S4f!|qEi2M4__x!yi%Mi2N4__p!#xd$N!vq,1=Q3ef!uN$g!z['gQ1Mf2!#7r%hO2f3!}<1!s+$M!s+$Nf0!{},!yH%!#~z$!zO%!s1$fBO!#w?$!}^~!}^/i2O1H!u^$Of0O1Q4^!{C04`Q!zf~!zf7Q!zFc!y9+S!#6e%!#B^&S4j!zAC4f!t'He!#kA$4k!#Cf1!y|C!yt%!yl61Mf1Q4RO2f0O2S4lQ3yf3!#8,&h!yB&mf1O2!ysDYQ1g!yf~!yfC!ya,n2001000010211000!s'$i2P4Hse!$&l$PQ4_eQ4XQ4Y!#Db~!#Db~!#DbNmO2S4nO3S4o!#Db\!sk$p!#P91!#DT~!#DT6q!#UH6n!#DT,r!#DT~!#DTm!#CCQoQ43!#CCU!#C1+pQ42!#C15Q!#B{~!#B{<n!#UB%s!#B{03O2S4t!#U?&~O2S4uO6S4v!#U?9nO2S4wQ1=Q4r!#B{9Q!#Be$4]Q!#B9%!sU%!#qX+S4x!#B94!#9t~!#9t[!#@Wq!~n$y!#VN&!#@:F!#9<8!#?x4mO2S4z!#?xJn!#VY%{!#?x~!#?xF!#?s~!#?su!#?;ky!#b+%|!#?;g!#?&1z!xL&}!#?&Jn!#?&~!#?&a!sL$PQ4xeQ4tQ4uO6O=Q1qQ25Q28!$^i%22!$`u'!$_w1!s>-!$_u/!s>-!$_s$Q!$_s$!s>,40Q48O7!s-%Q4@Q!#d%747!#d%%~!s4$AQ1Y!#d#~!#d#~!#d#,!#t'$!#d#Pc!#d#S4=Q!#cu&4KQ3|!#ck~!#ckJ!x5%D!x5&!#ci-!xv&PQ!#W]747!#W]$5!|b$4Q!xv0!#;^:!sS&W!sS&S51!#;\~!#;\~!#;\P!yu&e!#;Nm45Q!#T>H4i!w4$!#;7~!#;7~!#;7~!#;7x!#S>%c!#;%l4mQ3g!#:wEMQ1Y!#;P$52!#S-~!#S-d!sL$PQ51!#R~-!#3w%qQ!#HY747!#HY$5!v1%r!#3wH!sS%s!#3w'4!#3w~!#3w~!#3wWy!#3wq!#H=G4{!#3w~!#3w~!#3w~!#3w~|!#3ws}!#3wG52!#Gp~!#Gpk54!#Gp26Q27!#Gp,!%%M%!#Gp3!s>+!#Gp1!s>+!%$e/!s>-!%$c$!#H0$t!s>,3oQ3tO7!s-%Q40Q!$=d8!#4\$S55!wQ$1Q1V!#H0~!#H0~!#H0,!$Mu%!$=bOm!#H0S3~!$=b'4=Q3}!#H0~!#H0I!x5&7!x5&!$=V/!xv%!#N$93s!#N$$56!sg$A!xv~!xv~!xv9!#N$P!xvX!#N$-!xv~!xvM!x5%D!xv,!$2k+!xv%!#N$93s!#N$%7!sg$Q!xv0!#A/;!sS%W!sS&S58!#b^~!#b^~!#b^Qq!#N$s3r!#N$MV!#N$~!#N$~!#N$~!#N$~!~}0!#N$gn!#N$HV!#zV$59!#N$~!#N$l8!#z$/!#3w$!#N$93s!#N$%:Q!#N$%!#3wF!sS%s!#3w';!#3w~!#3w~!#3wWy!#3wq!#N$KV!#N$~!#N$~!#N$~!#N$~!#3wq}!#3wG59!#N$~!#N$l;!#N$-!#Mw+!%P/%!#Mw3!s>+!#Mw$Q!#Mw&!s>'4@Q4EO7!s-%!#hY<D!#AW%<!#AW&a!#4^E<!#AW&!sS$S5=!#[`~!#[`~!#[`QB!#hYtC!#AWMa!#AW~!#AW~!#AW~!#AW~!#N',!#AWh4?!#AWHa!#hY%>!#AW~!#AWl=!#hY/!#3w$!#hY:D!#AW%?!#AW&!#3wF?!#AW&!#3w%@!#3w~!#3w~!#3wWy!#3wq!#AWKa!#AW~!#AW~!#AW~!#AW~!#3wq}!#3wG5>!#AW~!#AWl@!#AW,!%cS$!%AT1!%k7'g01G2!%aO%!uM&I0p,2P0Q1^Q1df6f5f4f3O;S5AQ2;Q!%l:35A!%l:,!s=1!%l7'!s:-!%l4'O2O2O2ei2Q2Hb!uO$Qi2R3Hfi!s3$Ri2S3Hfo!s3$Si2T4bits!s4$Ti2U4hold!s4$Ui2V4fout!s4$Vi2W3fi!%>h$Wi2X1m!s1$Xo").
Qed.
Lemma exit_agree : forall m fin fout hold bits, agree_out LF mem m -> agree_out LF mem (EXM m fin fout hold bits).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$n<p%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005\S1:Q!s%'g012gS1;g013np,2spp,2P0g008O!sE$09ap,1cO1O2S1<p,2ZPp,1SO5S1=p,3memf4O3g015VS1>g0156S1?g005<!t0%O2S1@g00F@S1A!s9%!t6$g00CnS1B!u\51:S1C!s4$!ub&DO1!s$-4S1EQ1?Q1@Q!sw-P0Q1<O4S1F!sB5ZPQ!t6,C!s}+GO1S1HO1S1IO4S1J!s_2g00C1S1K!sg0!sU$LO1S1MO2S1NQ!sb%O!sb2Q!s]2!sX$PO1O2!s8$5O1S1QO4S1R!s_71SQ1Q!sQ&!xV$SO4S1T!sQ;!t1%P!uK%UO2S1V!te$g00WRS1WQ1@O1S1XO3S1YO3S1ZO3S1[O3S1\O3S1]O3S1^O3S1_!x@%g00GnS1`Q!s%-f5g00I0S1a!uO$!y~$J4S1bg00K1S1cQ!s%7g00KP!x$'S1d!s1,e!vA%I0g01?SS1ff4g01@0f1!ur$O2S1gO2S1hO2S1iO3S1jQ1aQ1NO1Q1bQ!sf'P0f3O2S1kO2S1lO3S1m!sM$!wE'QO2S1n!sZ&dg01@MS1oQ1K!vU$DO1Q1fg01A^g00<Dp,1sp,1cp,1rO3S1pO1S1qQ1gO2O2O1S1rO2S1sO3S1t!t50BQ!};%uO2S1v!t='Q!t8,!{6%7!ut%!tB%C4Q!t/%wf3!t-'xO2S1yO3S1z!t-$V!ud'g00T?S1{f2g00R1S1|!xf'!{3&}Q1{!vZ&S1~!v_$20O2S21O3!y@2!{n+G!|d,S2!sX$3!u/'~O2S24Q1>Q!y''Q1zQ1VQ21!s;1tQ1vQ1y!s;1mQ1nQ1s!s;1jQ1NQ1l!s;/f5!v^&if0g00OQS25Q1}g00P9S26p,1sO1O2S27g00QUS28g00BSS29Q1}O2S2:g00B7S2;Q29Q!sW,Q28Q29Q1|Q1}!s=-S2<O2!#5_$!s+%S2=Q!sb%!su%>g00RNS2?g00RjS2@!sf/f1O3pB0000i202HapB0120S2AQ2>Q2?!so&!t10!sF$Bg00SNS2C!~7+S2D!sT%p,1SO2!tQ'!s@$E!s4'{!sU+!u&3FQ!vD$!yn'!s%/!x{%2!xG$S2HO1S2IO1S2JO2S2KQ2:!tt'J!vC3!sH$L!t93M!uR'!v$%J!uz,!ut'N!ut1L!ut3O!t{'uO2S2P!tQ,1u!tQ2!sH%Q!tQ3R!tQ01u!tQ5S!tQ1Q!tQ3TQ!yl'T_S2U!x|,V!v/-U!yR9!sT-W!th3X!v;1U!y=3!tn'Y!tn1W!tn3Z!tn+V:S2[!t@,\!tn-[!tn9!sT-]!tn3^!tn1[!tn;_!tn1]!tn3`!z--7O1S2aO2S2b!tk-a!te3!sH$c!t_3d!t_1a!tY5e!tY1c!tY3f!tY,!{D%gO2S2h!tY-g!tY3!sH$i!tY3j!tY1g!tY5k!tY1i!tY3lQ2C!#9[,2m!~1'2ZPO2Q!~#0!sL'!tT3nQ1:Q1Wg00X2S2oO1g00X^S2pQ!s3&Y\Q1:f!xM$qg00ZXS2rQ1:!sB$[6S2sg00[ZS2t!s;'\ES2ug00\dS2vQ2vg00]DS2wg00]dS2xQ!sQ&Q2uQ!sG$Q!sB$^HS2y!#A&$`9S2zQ1:Q29O2S2{g00hbS2|g00_V!t~$3O2S2}O4g00aCS2~O7S30g00acS31Q2vO1Q!t79Q!t2$Q!sz$`\S32Q2}O4Q2~O7O8g00bE!s\,wO2S33g00bgf0f2g00cYg00d3S34g00dSS35O2g00e3Q!s8$eMf0f2O2Q35O3dg00f9!u<%f1O3O4S36i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!y#$4!sr$8Q29f0O2S37!xL%f1!y,04f0!#GH%4HZP!sO$8i257__arith!s~$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%Eg00M>S39g00?ZS3:Q1eQ3!~-$!#B=%g00CNS3;f0!#5V$cO2i2F1n!w_$FQ27Q2=Q2AQ2BQ2DQ2FQ2KQ2MQ2NQ2OQ2PQ2RQ2SQ2TQ2VQ2XQ2YQ2ZQ2\Q2^Q2_Q2`Q2bQ2dQ2eQ2fQ2hQ2jQ2kQ2lQ2mQ!}Y'!}G$Q!}O&Q2qQ!}>&Q2s!{P9!{g>g00_3S3<!yi$}Q!||%!#Lw12!#Bz'S3=O1S3>O2O3Q!}=$iIS3?!sc$!s`%}O2S3@Q11Q2IO1O3S3A!|d&S3BQ!}IH!t[3QO2S3CO3S3DQ32Q!t=%3@Q18O3S3E!}k+Q33Q3!xz%!y}%!yr%3!|B01Kf0Q3>O2Q2LO2S3F!xJ%!#F+&3G!#872!|U11O2S3H!s~$!|?&!s+$!|%&!s+$!{k&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!z4-Q3;Q1eO1S3IO2S3J!ts$eg00g2S3KQ19Q1iO2S3Lg00gRS3MQ1eQ1hO2S3NO6Q39Q!{1'g016dS3OQ1_!t$'!{1$!vD%Fg017mS3PQ1EQ1^!sH&IQ3PQ1FQ1]!s7'g019<S3Q!#9D%IQ1\!sR+!{i~!{iG!#8;?}Q!#86-!yGF;f0f0!x~$!xx,O!sS%!xn~!xn+!z8&2ZPO2e!vx~!vxd!}Q&!}p2!zk$RO3S3S!w9N!}Z%!}E%T!s3&!sp$U!wO~!wOBQ3J!#Sg+!t[$VO2eO7O5O5Q!|\/IO3eQ3LQ3NO6O9!#8^~!#8^\30!#7/H2{!xC7MO2O3S3W!#6vM!#@0&!#6g%MO2S3X!#6d0Q3!w{%!x;~!x;&!#5c,!z'%Q1NQ!#=g/!#=b~!#=bb!#<3P3WQ!#<$$Y!x8$!#;rN!#;`&Q3X!#a7$!#;^2Q!#;N~!#;N4!wl$!}0$Z!#;D$Q!#;?%lO2S3[Q!#;:%kO2S3\!#;:0!}W%!xU-!#;3%Q!#;-&!t&%!#;+'!s5-JQ1\!s5'QQ1NQ1IQ1[!s8&!#76~!#76bW!x_$W!#6uT!}S$]Q3]!#6k~!#6kA1NQ1N!#;8~!#;8fY!#5s+3WQ!#;,$^!w6QQ3]!#j{%!s1%!{E$_!#;+~!#;+BZ!|x&!tY%`!#;&'!#;+&!}<&3eQ3[Q3\!#;&~!#;&~!#;&3D!#:lV3G!#:b~!#:bEd!#:b,n!#:b~!#:b~!#:bCD!#?`&SO2S3aO3S3b!#:m]G!so$!#:m~!#:mHnQ3;Q1dO1S3cO2S3d!#:u0sO2S3eQ3MQ1dQ1rO2S3f!#:u+d!#:u,n!#:u<nQ3c!#:u,!s5%!#Nt-!s:&!#Nr~!#Nrg!}W+!#NrHQ3T!#Ns~!#NsEQ1n!#:_~!#:_f!|S%!#NXQQ3T!|N%!#NL~!#NLDdQ!#N?3!{1%O3eQ3eQ3f!#N=~!#N=~!#N=Bu!#N=$g!#N=\uO2S3h!#:Y~!#:YQv!#:Y~!#:Y~!#:YCgQ!#:N$i!#:N]h!#:N~!#:NMvQ!#:F$j!#:F0yO2S3k!#:F&xO2S3l!#:F8v!#:F<v!#:F0!s5+!#N=$!s5%!#N=-v!#:S~!#:Se!#N=%g!#6ZN3]!#N@%!}V$m!#N=~!#N=Ev!#:\~!#:\f!|a%!#N/Sm!#:\%!#M|~!#M|CjQ!#Mq7v!#:^&kQ3l!#:^~!#:^~!#:^BU!#:^$n!#:^\UO2S3oO!#q[31Sp,3HS0O2S3!#|4$!#b'~!#b';V!#:l~!#:lp!#w,O!$<^1!s/$3=O!$FL-1S3q!#xi%Q!#xF,r!#;zOn!#c9%s!#;zS!#x,'q!#x,'t!~V'o!#cK8!yN-1O2S3u!sz$!#<B~!#<B/V!#cY%v!#<B/2!tY$w!#cY%2!{7$x!#cY8V!#<B<V!#cY0V!#cY0!s5+OQ1[!s5-RQ1Z!s5-TQ1Y!s5'QQ1VQ1IQ1X!s8&!#8m~!#8mbn!yT$n!#d-TUO2S3yQ3y!#8o-1S!#<n~!#<n3VQ1V!#<n~!#<nfs!#d,,n!#d,%z!#<|Ry!#d,+y!#bR%{!w>~!w>B3v!}K&!tX%|!#=9,!#=?0V!#d2&wQ3x!#=?~!#=?~!#=?A22!#=?$}!#=?[22O2S3~!#K}2!#=1~!#=15!#Pw,23!#Pw~!#Pwq!#;{P}!#Pw$40!#PwT!#;i'~!#Pw:!#;[~!#;[423!#Pw$41!#;[04O2S42!#Pw&~O2S43!#Pw7!xU,!#;[3!t&$!#;[+!s5,JQ1\!s5-OQ1[!s5-RQ1Z!s5-TQ1Y!s5'!#;[,!s8%!#;[~!#;[h!$4mNQ3y!#;^$!~'$44!#;[~!#;[C23!#;[~!#;[e!}5&!#;MR44!#QK%!#;B~!#;BA41Q!#;7<!}I%3eQ42Q43O6O9Q1;Q!$jR&g01G2!$^<%!#Gt$2I0!$i<%qQ1wf4f3f2f1O;O3ei2G1H!uw$Gi2H4bits!s4$Hi2I4hold!s4$Ii2J4fout!s4$Ji2K3fi!$GJ$Ki2L1m!s1$Lo").
Qed.
Lemma exit_grows : forall m fin fout hold bits x, m x <> None -> (EXM m fin fout hold bits) x <> None.
Proof. intros m fin fout hold bits x H. unfold exit_mem6. repeat apply wbytes_grows. exact H. Qed.
Lemma exit_msg : forall m fin fout hold bits v, cell s6u_segs m (ZP + 48) 8 v -> cell s6u_segs (EXM m fin fout hold bits) (ZP + 48) 8 v.
Proof. ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$nLp%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005\S1:Q!s%-g01<eS1;g007CS1<f5g00C1S1=p,2ZPg00CnS1>!tY21:S1?Q!t\'@!s,%AO1S1BO1S1CO2S1Dg00K1S1EQ!s%7g00KPO1!s$%S1F!s1,Gf0O5g01:JS1HQ1<g00GnS1IQ!s%-f6g00I0S1J!tt$!un$J4S1KQ1GQ!u1$I0g01?SS1Lf5g01@0f2Q1>!v2$S1MO2O2S1NO2S1OO2S1PO3S1QQ1J!sc%ZP!sR$!uG$RO2S1SO1Q!t'-P0f4O2S1TO2S1UO3S1V!sb0MO2S1W!sZ&Fg01@MS1XQ1=!s}$?!ve$!vZ$O1Q1Lg01A^g00<Dp,1sp,1cp,1rO3S1YO1S1ZQ1NO2O2O1S1[O2S1\O3S1]!t{3!xu$^O2S1_!tG'Q!tB37!tB/C4Q!t/%`f4!t-'aO2S1bO3S1c!t-'1SQ!xm&B!wf%dO2S1e!v/'g00T?S1ff3g00R1S1g!sU'!y3&hQ1ff2!v2&i!w?%jO2S1kO3Q1DQ1Gf1!t72!s%%?Q!yo%!y-'lO2S1m!uP'iO2S1nQ!y8$Q1c!sp,eQ1k!s=']!s=,_Q1b!s='V!s=,WQ1\!s='Q!s=,SQ1U!s=%f6!s<'!w1&Pf0g00OQS1oQ1hg00P9S1pp,1sO1O2S1qg00QUS1rg00BSS1sQ1hO2S1tg00B7S1uQ1sQ!sW,Q1r!s7$gQ1h!s=-S1vO2!}l%!s+%S1wQ!sb&!su$xg00RNS1yg00RjS1z!sf/f1O3pB0000i202HapB0120S1{Q1xQ1y!so'!t1/!sF$|g00SNS1}!wT%!wy$~!sT%p,1SO2!s`'MO2S20!s4'f!sU+!u&221Q!vD$!zA'!s%/!y5%22!s,%3O1S24O1S25O2S26Q1t!t+&25!vC2!sH%7!t938!uR'!v$$25!uz,!ut&29!ut0!sh0!sF$:!t{'^O2S2;!tQ,1^!wn3!sH$<!tQ3=!tQ01^!tQ5>!tQ1<!tQ3?Q!yl'T_S2@!x|+2A!v/-@!yR8!sT/B!th3C!v;1@!y=3!tn'D!tn1B!tn3E!tn+V:S2F!t@,G!tn-F!tn9!sT-H!tn3I!tn1F!tn;J!tn1H!tn3K!z--7O1S2LO2S2M!tk-L!te3!sH$N!t_3O!t_1L!tY5P!tY1N!tY3Q!tY,!{D%RO2S2S!tY-R!tY3!sH$T!tY3U!tY1R!tY5V!tY1T!tY3WQ1}!#:8,2X!~1'2ZPO2Q!~#0!sL'!tT3YQ1:g00WRS2Zg00X2S2[O1g00X^S2\Q!s3&Y\S2]Q1:f!xU$^g00ZXS2_Q1:!sE$[6S2`g00[ZS2a!s;'\ES2bg00\dS2cQ2cg00]DS2dg00]dS2eQ!sQ&Q2bQ!sG$Q!sB$^HS2f!tc%`9S2gQ1:Q1sO2S2hg00hbS2ig00_VS2j!sA$3O2S2kO4g00aCS2lO7S2mg00acS2nQ2cO1Q!t:9Q!t5$Q!s}$`\S2og00_3S2p!s<$kQ!tI&CO2O3S2qO4Q2lO7O8g00bE!sw,dO2S2rg00bgf0f2g00cYg00d3S2sg00dSS2tO2g00e3Q!s8$eMf0f2O2Q2tO3dg00f9!uZ%f1O3O4S2ui214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yM$4!sr$rQ1sf0O2S2v!xr'=f1!uC$S2w!y^04f0!y4$p,4HZP!sZ$xi257__arith!t1$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%ES2yQ1qQ1wQ1{Q1|Q1~Q21Q26Q28Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2CQ2DQ2EQ2GQ2IQ2JQ2KQ2MQ2OQ2PQ2QQ2SQ2UQ2VQ2WQ2XQ!}N$Q2Z!}7$Q!}?&Q2^Q!}'&Q2`!{:9!{Q@!{A2!#It/Q!#=I$!#=M$zO1S2{!{`%|Q!}$$iIS2}!sf$!sc%hO2S2~Q11Q24O1O3S30!|1&S31Q!}1I!t^%q!sy'MO2S32O3S33Q2oQ!t=&~Q18O3S34!}8+Q2rQ2u!wP$!y?%!y4%3!{g1=f0Q2{O2S35Q27O2S36!{r$=Q2w!t:&7!#8-2!{s11O2S3!y&%!{]&!s+$!{G&!s+$!{1&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!ti&1Dg00CNS39Q1GO1S3:O2S3;!tv$eS3<!z4~!z4_m!x_Jh!xF$k!x8N!#4o&f1!wo1Q2x!sQ$!w_~!w_%g00M>S3=g00?ZS3>Q1GQ3>!wu%!#<E$39f0O!yB$?!wn$i2F1n!u8$F!wu~!wu^!}VRkQ!}K%@Q2oQ!}=P!}$'f1!}#&A!}#4Q!|o~!|o6!wx&!|d$B!|d%g00g2S3CQ19Q1PO2S3Dg00gRS3EQ1GQ1OO2S3FO6Q3=Q!xm'g00N]S3GQ1uQ3;!#BO%S3H!s6$?Q1D!#BG$!xq~!xqJg011_S3I!#8{T!#7&%!}b'!sSB!y2$!#A[+7!y2FG!#5I&=f0!#@$$3J!y=&Kf0!#QJ%!sB$!s:$LQ3J!#F=%!#7N+O!t'%!yS~!yS&3GQ!xL&B!xL&eQ3DQ3FO6O=Q2yQ!#7A~!#7A~!#7A1!#>`1RO!~X$M!#7WU!~U&RO2S3N!#7b~!#7b=!}i/!z+'S!#7V,O!#4=%!#7Q~!#7Q~!#7Q23M!#7Q%P!#7Q[Q3N!}#$!#7O~!#7OF!wo$:O2S3Q!#7M$Q!#7H%UO2S3RQ!#7C%TO2S3S!#7C0!#3a%3;Q1SO2S3T!s4$O!#7<~!#7<QQ!#77\!}B+!sSBP!#77Y3K!#6s%!}o$U!#7,&Q3U!y,%!#7'~!#7'F!x;%Q!#7'+RQ3S!#7'~!#7'~!#7'83@!#6mV3A!#6c~!#6cEF!#6c,W!#6c,V!#6c~!#6c~!#6c:@!#SF,4O1S3WO2S3XO3S3Y!#6v]AQ3W!#6v~!#6vJWQ39Q1FO1S3ZO2S3[!#6~0\O2S3\Q3EQ1FQ1[O2S3]!#6~+F!#6~0!v8$^!s4$V!#6~~!#6~~!#6~1@!#6~HY!#6~\3L!#6t+L!y'%!#6t~!#6tF!x1%[!#6t+\Q3]!#Fy~!#Fy~!#FyH^!#Fy$_!#Fy\^O2S3`!#7<~!#7<Q_!#7<,a!#7<~!#7<~!#7<:_Q!#7%$b!#7%]`!#7%~!#7%M_Q!#6y$c!#6y0bO2S3d!#6y&aO2S3e!#6y;_O2S3f!s4$a!#6y~!#6y~!#6y1_!#6yHb!#Fyb!}o$g!#7'+g!#7'~!#7'L!x;%c!#7'+dQ3e!#7'~!#7'~!#7'HdO2S3hO3S3i!#7-\!sk$jO!#lV31Sp,3HS0O2S3k!sj$!#W7~!#W7;e!#7<,l!#7<~!#7<g!#gWH!#sg5?!#sm&z!$7c+O1O1S3mO2S3nO3Q2iQ!#sK,o!#8MOiQ32O3!#8JS!#s/&3mO2!#s+%p!~U'j!#XW8!yQ-!wz$q!sz$!#8j~!#8j/e!#Xe%r!#8j0kO2S3s!#Xe&jO2S3t!#Xe;eO2S3u!s4$l!#8j/p,5Hd_ZSg00M\!#jJ$2{p,1SQ3mO4S3v!#f5'!sC'O2!$8P$S3w!s?'!sT%2!#j4'xQ3GQ!t=&r!t=&S3yf0Q3w!{K~!{K$p-0!xU$!{Q4g00Y>!s>$]Q1:f2O2f1g00Z:!y~$O4S3z!{qa|Q2oQ!$,z%!$A+%2S3{!{E+|!{E+!#kd]!{b%{Q!#5z$}!t'&g012C!sc7f4O6S3~!|%Ei2G4__x!y+%Gi2H4__p!$,7$H!vq,1uQ35f1O2S40!yt'7Q1=f2!#6s$41O2f3!|L1!s+$G!s+$Hf0!{;,!|y$1D!ye%!yQ$fAO!$'Z$!|i~!|i%i2I2H!$64$If0O1Q3x!zV~!zVAQ!z6c!y%+nO!#qx0S42!z1C3~!t'H}!#6j'!#BD,!yiC!ya%!yY61=f1Q3mO2f0O2S43Q3Gf3!y/&4!#y/$Q2w!$9p/!y^<D!#s3$44Q1e!ya~!ya=!y[,n2001000010211000!s'$i2J4Hse!$7/$JQ3yeQ3sQ3t!#CM~!#CM~!#CMHlO2S45O3S46!#CM\!sk$7!#NX2!#C?~!#C?5!#SU-m!#C?+48!#SU~!#SUh!#B-O46Q3X!#B-U!#At'47!#SR:!#Af~!#Af5m!#SR$49!#Af0nO2S4:!#SR&iO2S4;!#SR;mO2S4<Q1uQ48!#Af7Q!#AP$3wQ!#@|$!sS&9!#@|&4=!#@|~!#@|D!#9LE!#?wp!~L%>!#T_&!#?ZF!#8o8!#?@4!~f$?!#?@Jm!zE%!#?@~!#?@=!#?:~!#?:o!#>Zj4>!#3>'!#>Zc!#>I1?!#3W%!#>IE44!}j$!#>>~!#>>Y!sL$JQ4=eQ4:Q4;O6O=Q1;Q1<g01G2f6!$Dm%!u/$I0p,2P0Q1ZQ1`f5f4f3f2O;!$bW&O5ei2K1H!tB$Ki2L1v!s1$Li2M4bits!s4$Mi2N4hold!s4$Ni2O4fout!s4$Oi2P3fi!$?S$Pi2Q1m!s1$Qo").
Qed.

(* [comment removed for export] *)
Lemma memi_msg : forall regs0 m0 ob v, MEMI (SAVED6 S P0 P0 regs0 X) m0 ob -> cell s6u_segs mem (ZP + 48) 8 v -> cell s6u_segs m0 (ZP + 48) 8 v.
Proof.
  intros regs0 m0 ob v HM H.
  pose proof (FINV_agree _ m0 (MEMI_FINV _ m0 ob HM)) as Hag.
  apply (cell_agree_out s6u_segs (FF1 sp P0 ON) mem m0 _ _ _ Hag); [| lia | cbn; lia | exact H].
  unfold FF1. intros x Hx. cbn [in_franges]. clear - Hx Hd_spZ Hd_PZ HZP0 HZP1. unfold sep in *. lia.
Qed.

Theorem inflate_fast_bk_correct : forall regs,
  getr regs 1 = ra -> getr regs 2 = zw (sp + 160) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> 0 <= ir_out r < 2 ^ 32 ->
  cell s6u_segs mem (ZP + 48) 8 (msg6_addr (ic_msg c)) ->
  ff_ok_bk s c r = true ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_inflate_fast) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ getr R 2 = zw (sp + 160)
    /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
    /\ FPOST_w s6u_segs LFX DFX msg6_addr mem sp c r ZP S I0 P0 P0 m' (inflate_fast_bk (mkW s c r)).
Proof.
  intros regs H1 H2 H10 H11 Hir Hmsg Hok.
  pose proof (inflate_fast_bk_run regs H1 H2 H10 H11 Hir Hok) as HR.
  rewrite inflate_fast_bk_eq. destruct (ff_loop_bk s c r) as [f mm].
  destruct HR as (R & m0 & Hms & C2 & Ckeep & Cg3 & Cg4 & HM0 & HFB & Hx).
  exists R. eexists. split; [exact Hms|].
  split; [exact C2|].
  split.
  { intros k Hk. unfold if_kept in Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|Hk]]; [exact Cg3 | exact Cg4 |]. apply Ckeep. cbn [In]. clear - Hk. tauto. }                  
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (Z.div_pos (f_bits f) 8 ltac:(lia) ltac:(lia)) as Hq0.
  pose proof (Z.mod_pos_bound (f_bits f) 8 ltac:(lia)) as Hm8.
  pose proof (Z.mod_pos_bound (f_hold f) (2 ^ (f_bits f mod 8)) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  rewrite If6_run.ff_fin_eq by lia.
  pose proof (MEMI_out _ m0 (f_ob f) HM0) as Mout. pose proof (MEMI_len _ m0 (f_ob f) HM0) as Mlen.
  pose proof (MEMI_ob_b _ m0 (f_ob f) HM0) as Mbytes. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B.IfwCtx.MEMI_scalars C _ m0 (f_ob f) HM0) as Msc.
  pose proof (MEMI_FINV _ m0 (f_ob f) HM0) as MF.
  pose proof (FINV_agree _ m0 MF) as Mag. pose proof (FINV_grows _ m0 MF) as Mgr.
  pose proof (memi_msg regs m0 (f_ob f) _ HM0 Hmsg) as Mmsg.
  destruct (exit_zs (xmem m0 mm) (f_in f - 0 + 0) (f_out f) (f_hold f) (f_bits f) ltac:(lia) ltac:(lia) ltac:(lia)) as (Z0 & Z8 & Z24 & Z32).
  replace (f_in f - 0 + 0) with (f_in f) in Z0, Z8, Z24, Z32 by lia.
  unfold FPOST_w, If6_run.ff_post.
  assert (COMMON :
    arr_len (f_ob f) = ON /\ (forall i, 0 <= i < ON -> 0 <= arr_get (f_ob f) i < 256)
    /\ cells s6u_segs (EXM (xmem m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)) P0 1 1 ON (arr_get (f_ob f))
    /\ agree_out LF mem (EXM (xmem m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f))
    /\ (forall x, mem x <> None -> (EXM (xmem m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)) x <> None)).
  { split; [exact Mlen|]. split; [exact Mbytes|].
    split; [apply exit_out; [lia | lia | lia |]; apply xmem_out; exact Mout|].
    split; [apply exit_agree; apply xmem_agree; exact (agree_out_weaken _ _ mem m0 Mag FF1_FF)|].
    intros x Hx0. apply exit_grows, xmem_grows, Mgr. exact Hx0. }
  destruct COMMON as (Q1 & Q2 & Q3 & Q4 & Q5).
  pose proof (exit_scalars (xmem m0 mm) _ (f_in f) (f_out f) (f_hold f) (f_bits f) ltac:(lia) (xmem_scalars m0 mm Msc)) as Qs.
  destruct mm as [[md [a|]]|];
    cbn [w_c w_s w_r ic_input ic_total_in ic_total_out ic_adler ic_data_type ic_outbuf ic_next_in ic_avail_in ic_next_out ic_avail_out ic_msg
         icset_outbuf icset_next_in icset_next_out icset_avail_in icset_avail_out icset_msg
         f_in f_out f_hold f_bits f_ob is_hold is_bits iset_hold iset_bits iset_mode] in Qs |- *.
  all: replace (if f_in f - f_bits f / 8 <? x_last X then 5 + (x_last X - (f_in f - f_bits f / 8)) else 5 - (f_in f - f_bits f / 8 - x_last X))
         with (5 + (x_last X - (f_in f - f_bits f / 8))) by (destruct (_ <? _); lia).
  all: replace (if f_out f <? x_end X then 257 + (x_end X - f_out f) else 257 - (f_out f - x_end X))
         with (257 + (x_end X - f_out f)) by (destruct (_ <? _); lia).
  all: split; [reflexivity|]; split; [reflexivity|]; split; [repeat split; reflexivity|].
  all: split; [exact Q1|]; split; [exact Q2|]; split; [exact Q3|].
  all: split; [exact Z0|]; split; [exact Z8|]; split; [exact Z24|]; split; [exact Z32|].
  all: split; [exact Qs|].
  all: split; [| split; [exact Q4|]; split; [exact Q5|]; lia].
  - apply exit_msg. apply xmem_msg_some.
  - apply exit_msg. apply (xmem_msg_keep m0 (Some (md, None)) _ I). exact Mmsg.
  - apply exit_msg. apply (xmem_msg_keep m0 None _ I). exact Mmsg.
Qed.
End Walk.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
