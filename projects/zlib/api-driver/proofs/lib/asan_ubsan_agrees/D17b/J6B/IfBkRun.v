(*            (E24b, IfBk6): inflate_fast's loop, exit and post in inflateBack's mode: J6U/If6_run with
   WB = P0 and the back-mode model (fast_trip_bk, inflate_fast_bk).  The safety check is J6S/InffastSafe's
   trip_ok with the window length taken as the output length (the window IS the output buffer). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require If6_7 If6_8 If6_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfBkModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import IfBk5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import IfBk7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import IfBk8.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IfBkRun () := KReplay.lz_vm "##tDC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arr!tD<4prod!td/!vd4Z00C9!t`Z3J6U:InffastCtx6MEMINV!uW\4D17b3D6U6Segs6u8s6u_segs!vQs7arr_len!s~l<InflateState9ic_outbuf!v$bJ6U5If6_16SAVED6!wn_S!wn/ffx_of!su_B6IfwCtx:MEMI_saved!su\2E16SymAux6fcells!{4<3nat00C46Stdlib5Lists4List2In!w3k9!w3%_ok!tV25Logic3and00C5!tR&6ZArith6BinInt1Z2le!#4a=Z01!s`<3add!sC<6of_nat!t%@2C<!uxbB7IfBkRun3FXG4Walk4xmemK!#5&B1K!#4-@1!y2f@!y2%_store_farC8!szZ7CatExec6wbytes!tj_:SymEx2Expr2zw!#:v:?!s<26BvBase=Z_to_le_!tU$K!{[@2!sEA1!{ce8InflCtx69msg6_addrC!{f78eq_ind_r!xBf3sep!|s82or00K!s@;!|R=>pow_pos_nonneg!#8-x:is_lenbits!~e>t!~G=pow!ul84True!#3b=:pow!uP'!#5Z&9micromega9SatDivModCZ_mod!sP&!sW'!#3`;modulo!vIy7is_!vF$!t+x;is_distbit!|M=4list01I!vO5:ZM!s1';!v3%!th$!#CJ=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op203K!v=A1!#;{C2!wF<8B!ul&C!zs@CZ!sT$Checker_sound!#628eq01!x==bool!#6l3!sF31I!t$;0!ttA=!tt0C!{G<4fi!u5;or02C!vm<length!#>LcD!sn%_!#='1!xzG5!ylE7!#H;_9IfwLayout=isl_scalars_wI!#6Uw=i!s3%_state!#Qgm!#M<1set_mode!v9nw_upd!s{o@!s{$write_other!#NB_8IS!s}%8isl_SIZE!#5{E6!sJF3!#Bk_MemRel9!s7$_out!#Ufj5FFall!#=0A2!u1f@!u1+_!#IJd!sz&;sub_frang!suhA!su-_later!ung!s{/here!szgcell!{Xh!sz,?!sz-sam!tug4cell!#:275False!#]l`!#3]7!#Ig?3sub!sC=div!#]Zr6wrap32!s}l;!#7C%Fast6x_last!t&x5x_end!#9J~hold!xkt!s{$!#\Ph69exit_mem6!u}~!#N6}8ic_input!#C573and01!#C6+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI!#ZHI<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'38symmetr!sQF<eq_S!sT%ic!#6i;7add_0_r!#XoBdiv!#Xo0".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$5Vp%1p%2p%3p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1g002iS15Q10Q12!s%4!sO&6O1S17!s2%8O1S19O1S1:O1S1;O2Q1;g003LS1<Q!sp&!sR&=O1pB1!t^%3nQ1<g005BS1>g005bS1?Q1<Q1?O1O2S1@!t\$6@g007OS1Ap,3memp,2spg008aQ1?g00:9p,1cO1O2p,2ZPp,1Sp,2P0g00;YS1B!s7+!s'$f3g00<hp,1sp,1cp,1rO3S1CO5f2f1O:g00>7Q!t:0!sN%!t%/Q!s|44Q1CO5S1Df3f2f0O;g00?FS1E!sq$2spf3Q1DO4Q1>!s%$?g00@PS1FO2S1GQ1?O2S1Hg00@oQ1Hf!t066!t0&IO3S1Jg00AF!sH27Q1Cf1f0O7i202HepB0120i211!s1%1Q1HQ1J!tN$GQ1?p-0f1!t\%Q1F!s4$g00BXg00C3S1Kg00COS1Lf!wS$MQ!s8%mS1N!sO$DJS1Of0O1O2g00DjS1P!yD44O1!s$,S1QO2O2i221pi231oi241wn2001122000120123124i251z!s?&1!s?'2125pB1120!s+$1!y@$@Q!w%,g00EHS1Rf6f0O2!v`57!v`$O4f3!s^$!un%!z+%!sl-Q1Rf8g00F`S1SQ1@f0O2!st79!st'0!sn0<!s4$!st0<Q!so$g00GBS1T!sU-!yA$4!t-9=!t-/g00GbS1U!s},Qg00I6f=g00J>Q1N!z_$Q!wI31!}g&!wI,VO2S1W!|g$KHS1Xg00LES1YQ!s%7g00Ld!sb,Z!s1,[g00MCS1\!xo%S1]O3!u:5>!zr&^!to$1S!tn$7O1S1_O2S1`Q1XQ1Zf3O2S1aQ!uU0f=Q1^Q1WQ1]f9g00NXS1bQ1FQ1[Q1Fg00O6S!}M$!sT$!sO$!zK%4i261n!{W$6p,6Hd_spZQ!sQ,!vG<!vJ'S1!ui-eO1S1fO4g00P=S1gQ1K!w3%!sr$O2S1h!sw$O2S1i!sC+ZPQ1fO2!sM$O2S1jQ!ty3Q1[O1S1k!xN%ig00PWS1l!sh$hQ1WO2S1m!sv%!sW$kO2S1n!sw+og00Q1S1p!u?'!u0&qg00QYS1rp,1s!w_%sg00S:S1tQ1LQ1qO2S1u!t#$LQ!sM,Q!sE$g00SVS1vQ1q!sB-S1wO2!#7[$!s+%S1x!sg'!su$yg00T3S1zg00TOS1{!sf/f1O3pB0000i272Ha!w_$7S1|Q1yQ1z!so'!t1/!sF$}g00U3S1~!yN%_O2S20!sT%p,1SO2!s`'!s@$1!s4%g00UdS22!sZ+!u/223Q1p!tl$P!xa'1Q!x]%S24O1S25O1S26O2S27Q!vF+26!v@'Q!v;%!sH%8!t+39!uJ'!ux$26!ur,!ul&2:!ul0!sh0!sF$;!tn-8O1S2<O2S2=!tY-<!tY3!sH$>!tY3?!tY1<!tY5@!tY1>!tY3A!tY%g00VDS2B!x|+2C!t\-B!yW1!tb'!sT-D!th3E!th1B!y=3!tn'F!tn1D!tn3G!vI-9O1S2HO2S2I!tk-H!te3!sH$J!t_3K!t_1H!tY5L!tY1J!tY3M!tY,!y\%NO2S2O!tY-N!tY3!sH$P!tY3Q!tY1N!tY5R!tY1P!tY3SQ1~!#4/%!|#$T!|A'2ZPO2Q!|7'Q22!sL,!tT3U!xh+WbS2V!x:,W!uH-V!xh9!sT-X!s~3Y!uT1V!xh;Z!uZ1X!uZ3[Q1?!#;Z$YDS2\g00YdS2]O1g00ZPS2^Q!s3&[!#<%%[NS2_Q1?f2O2f!s?$l!#E:$4S2`g00\JS2a!s8$g00\hS2bg00]LS2c!s;'^7S2dg00^VS2eQ2eg00_6S2fg00_VS2gQ!sQ&Q2dQ!sG$Q!sB$`:S2h!tR%`eS2i!s1%aHS2j!u:$3O2S2kg00akS2l!s9$QO2O3S2mg00bNS2nQ!sQ&!#82%2S2oO4g00c5S2pO7S2qg00cUS2rQ2eO1Q!tZ9Q!tU$Q2mQ2nQ!tV$Q2oQ!tA&VO2S2sO3O4Q2pO7O8g00d7!sm,fO2S2tg00dYf0f2g00eKg00eeS2ug00fES2vO2g00feQ!s8$g?f0f2O2Q2vO3dg00gk!t7$Lf1O3O4S2wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y8$;i2<4__x2!s4$!#BN$?!yC$Nf0!#='$2xf!vI$y!s=&1!s=&zQ1Nf2!uh$!yk0;!s+$<f0!#I]%2spfAO3i2=7__arith!tV$=i2>7__sat65!s7$>i2?!s7&6!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s7%70!s7$Ci2D!s7&1!s7$Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G!s7&4!s7$Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7%8!tx%MO3i2N1H!wO$Nf0O1Q1jg00hJS2{Q1mQ1oQ1sQ1xQ1|Q1}Q20Q23Q27Q29Q2:Q2;Q2=Q2?Q2@Q2AQ2CQ2EQ2FQ2GQ2IQ2KQ2LQ2MQ2OQ2QQ2RQ2SQ2TQ2UQ2WQ2YQ2ZQ!~i'Q2\!~R$Q!~Z&Q2`Q!~0&Q2b!{w9!|6@!|0%k!|0'f!}K%|!|L$o!|6&Q!}%Ii!sw1sO3S2}!t#'_O2S2~O3S30!t&0O8Q2tQ2w!w,$!wU%!wJ%:!{i%!{a9fO2S31f1!#AS%N!{a&VO2S32!t;%33f!{a=sp!{f$fAO!ym%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$MO3!yQ,n20010!s#$211000!s'$i2O4Hse!~u%Og00hdS34Q1=Q1]O2S35g00iDS36Q1[Q!#KT'37O6!z8~!z8+!z54_Q1?f!tP$8!z?a!y5%!#SW4!s%8eO1O1S39O1!s$7S3:O2!yt$k!zxQ!tR%LO2S3;!sf0!z\C!zS&3:!#T6$M!z,/!z#+4Hsp0O!#5#$!z#~!z#%!#A<'spO2eS3<!y4~!y4<!y&cmg00jZS3=g00kAS3>!wl-qO2S3?Q10Q25O1O3S3@!x[QmQ2nQ!sy%3?Q1:O3S3A!x^OtQ2xQ28!#4&$2z!#GM2!xg11!xg~!xg5h!t[$eS3B!xe~!xe{3;Q3=!}2,S3C!x@I!}j&}!x2Q1Lf0O2S3D!#HL%32!x46ZPp,4HZP!}u~!}u7Q1WO2eQ!#[M,!#;,&!#[C'2!z5&0126!~A~!~A||Q3=Q!}qR!#>y$!}cS31!}c+33!}c9!xU'!}c~!}c6n!}c%Q35Q37O6f8O>!xa'Z!s+$!#_0,`!#a''!xa%S3E!#a%&S!#a%/!#bY%!#`},!#;t-S3FO4Q!#`k%h!#\M$S3G!yt%!sc$3F!#`\+3H!tR4Q1ZO1S3IO4f0Q3GQ!#`W+`O2S3J!zf'`Q3IO2S3K!sr+L!#GG~!#GG`qQ!#PbW~!#PW,!#FCM!#Nj$!#N`'_!#N`<1S!#N_'!st$!#E|~!#E|3Q3HQ2{Q3JQ!x%~!x%d!#LJM3FO2O3S3M!#LJe~O3S3N!#F;,6O1S3O!t/%P!#LOd3FO2S3Q!#LO3_O2S3RQ3OO2S3S!#LOA1S!#LN~!#LNR!sN$OS3TQ!#LD%aO2S3UQ36!#p#&3VO6Q3<Q!#@K~!#@K^!#?vP3N!#:EM!#?l+R!#:=41Sp,3HS!#?j~!#?j7`O2eS3W!#:20!#8,&!#?m5S3X!#EL~!#ELzM!#?pVP!#?pWQ!#?p+S!#?p7!xY&!#?n~!#?n33K!#JS&YQ3UQ3V!#?q&!#}q/=!#}q$Q!#}l03!s<$?f0O2!#}t&^O4ei2P1!#uV$P!#^j$!#{6/;!#|,4<!#|,$3ZQ!#{q'1O2S3[f7!z=,3EQ!#3D'3[O2S3\!#3D%!sR$]!#3D'!zr/3XQ3YQ3\Q3]O6f6!uN4;!uN81Q2r!s0$!uL&3ZO4en101123!#5,$1250!#e|$3i2Q2md!s2$Qf1f0O2!$'p/112512!#5v$2f0!t+$!tR15!t<$@!#mz$I!t85200i2R3Hin!w|$Ri2S2HS!s2$Si2T2HM!t'$Ti2U2mm!s2$Ui2V2ob!s2$Vi2W2m!#n3$Wi2X5regs!s5%Xo").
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
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##oap%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1O1S14!s,%5O1S16O1S17O1g003LS18Q10Q11Q!sJ'9O1pB1000Q18g005BS1:g005bS1;Q18Q1;O1O2S1<!sh$kdS1=g007OS1>p,3LFXp,3DFXf1p,1Sp,2P0p,1sO7!sb$<Q1=Q!sO1g00EHS1?f3f0O2!s[+!sU%g00m9S1@f0Q1:Q!tO,Q1@f0g00n_S1Ap,1sf!tb$Bi201pi212mdi221on2001120000120121122S1Cp,1si232mmn101123000210!sO$O7f1!tw$!t>1!u,3Q1?f5g00F`S1DQ1<f0O2!u50CO7f0!si08!s4$!so79Q!sj$g00GBS1E!s\-f2f0O4!t%2!uh%2O2!t1&g010?S1F!vx5I6f:g00J>g00CmS1Gp,2ZPg00DjS1H!yH21:S1IQ!yK'!yQ'JO2S1K!x[$KHg00LES1LQ!s%7g00Ld!sc/!sg%Mg00MCS1Nf0!yP%OO3!y20f3g011T!u42f:!sK0Q1KQ1Of8g00Q1S1PQ!u5&!t|$S1Qg00QYS1R!z'$!t5$Sg00S:S1Tg00COS1UQ1QO2S1Vg00C3S1WQ1UQ!sW,Q1TQ1Ug00SVS1XQ1Q!sB-S1YO2!{|%!s+%S1ZQ!sg&!sz$[g00T3S1\g00TOS1]!sf/f1O3pB0000i242HapB0124S1^Q1[Q1\!so'!t1/!sF$_g00U3S1`p,1S!uf$4O1S1aO2S1b!s\%p,1SO2!sh'!s@$c!s4%g00UdS1d!sb%a!yX$!u70eQ1P!tt$HQ1I!s%1!vr&f!s,%gO1S1hO1S1iO2S1jQ1V!t?'i!vU'Q!vP&!sH$k!t93l!u_'!v5%i!v/,!v%'m!v%1k!v%3n!t{-5O1S1oO2S1p!tY-o!tY3!sH$q!tY3r!tY1o!tY5s!tY1q!tY3t!tY%g00VDS1u!y9,v!t\-u!yl1!tb'!sT-w!th3x!th1u!yR3!tn'y!tn1w!tn3z!vI-6O1S1{O2S1|!tk-{!te3!sH$}!t_3~!t_1{!tY420!tY1}!tY221!tY-gO1S22O2S23!tY,22!tY2!sH%4!tY225!tY022!tY56!tY0!sh0!sF$7Q1`p,2ZP!|4%28!|N'2ZPO2Q!|D'Q1d!sL,!tT39!xh+WbS2:!x:+2;!uH-:!xh8!sT/<!s~3=!uT1:!xh:2>!uZ1<!uZ3?Q1;g00YDS2@g00YdS2AO1g00ZPS2BQ!s3&[NS2CQ1;f!t[$Dg00\JS2EQ1;!sE$\hS2Fg00]LS2G!s;'^7S2Hg00^VS2IQ2Ig00_6S2Jg00_VS2KQ!sQ&Q2HQ!sG$Q!sB$`:S2L!tc%akS2MQ1;Q1UO2S2Ng00jZS2Og00aHS2P!sA$3O2S2QO4g00c5S2RO7S2Sg00cUS2TQ2IO1Q!t:9Q!t5$Q!s}$bNS2UQ2QO4Q2RO7O8g00d7!s\,JO2S2Vg00dYf0f2g00eKg00eeS2Wg00fES2XO2g00feQ!s8$g?f0f2O2Q2XO3dg00gk!u?%f1O3O4S2Yi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xF$!#>S$TQ1Uf0O2S2!#9N%f1!xL08f0!#;T$3HS0O2i297__arith!sy$9i2:7__sat65!s7$:i2;!s7&6!s7$;i2<!s7&7!s7$<i2=!s7&8!s7$=i2>!s7&9!s7$>i2?!s7%70!s7$?i2@!s7&1!s7$@i2A!s7&2!s7$Ai2B!s7&3!s7$Bi2C!s7&4!s7$Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7%8!tx%IS2[Q1SQ1ZQ1^Q1_Q1bQ1eQ1jQ1lQ1mQ1nQ1pQ1rQ1sQ1tQ1vQ1xQ1yQ1zQ1|Q1~Q20Q21Q23Q25Q26Q27Q28Q29Q2;Q2=Q2>Q!|{$Q2@!|d$Q!|l&Q2DQ!|X&Q2F!zg9!z~>g00`eS2\!t$$QQ!|>&!#C+-IQ!#I`3Q!#==$O1O1S2]!#BZ12^O2O3S2_Q!|x$kAS2`!t+$!t%%QO2S2aQ11Q1hO1O3S2b!|D&Q!|~I_Q2UQ!sy&aQ17O3S2c!}/+Q2VQ2Y!wW$!xZ%!xO%7!{^1Gf0Q2^O2S2dQ1k!#@[%Gf1!s;&e!#9N2!{q/!|3$212!xu%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!tc%p,1Sg012lO2S2f!tg$eS2g!z$~!z$_S!x3JN!x3$!z42JO2S2hO3S2i!x>N!#4l&!x/%!sk%j!x+52ZPp,4HZP0!x-~!x-0g00NXS2kg00@PS2lQ1MQ2l!xD%Q1Kg00DJS2m!#Kh%2n!xJ$i2J1n!uS$J!#3S~!#3Sx!x@4HQ2]O1S2oO2S2pO3Q2OQ!~NS!sy%i!sy'aO2S2qO3!yW$!~VXoO2!~S-Q2j!s{$!~Q8!yK+!~S~!~S7Q1KQ2mQ1M!y1%r!~U%g00hdQ19Q1OO2S2sg00iDQ1MQ!#RE'2tO6Q2kQ!z''g00P=S2uQ1WQ2fQ1KO2S2v!s4$n!#O,$O2!z'%p,5Hd_ZSg00O6!#Ee$2op,1SQ2^O4Q!si%!#Ty%!va$!se%S2w!#4U+!#6<%x!#F_%S2y!s^&2x!tI&z!s4$r!sb'{O2S2|f0Q2w!{S~!{S$p-!#Xf$!{Y4g00[!sA$!#Ew$2O2f!s:$l!zO$O4S2}!{yg!#EC$!#V:%2S2~Q!{v%!#Dd,!{v'g014;S30!#F_814_!s?7f4O6S3!|ZI!s+%~Q2hO3S32Q!|]+!#F>'!|_Di2K4__x!yS%Ki2L4__p!#E3$L!w1,!#<D'oO2f0O2Q2uf3!{H'Gf2!#7T$33!}7$f1!#Ll/128!s+$K!s+$Lf0Q2z!}G&1SfAO!#Ca$!}F~!}F%i2M2H!#L|$Mf0O1Q2y!zi~!ziAQ!zIc!#Aq$~!#6~2!z%9!srG32!sr'31!yKE!yC%!y;62df1!y4$!s3$eQ33O2f3!x{@!#5}'1a!#4:&!y4~!y4;!y-,n2001000010211000!s'$i2N4Hse!#NQ$NQ2|eQ2uQ2vQ2{O2eQ2sQ2tO6O?Q2[Q2gO!#f$9:!#f$$Q!#e{03!s<$;f0O2!#f'93O2O7ei2O1!#a5$O!{#$!#f13f8!#c{/f1f6!t^A8!t^81Q2T!#62%!t\2B!tT$P1z!#io$200021112P0!#38$!#3L$1f1f0O2!#j\/112P!sF'0f0O1f0!ta92!tK$<O1!tG-p,1sO7e!tC2!w\$Q1H!sz$Q!s+$3i2R2m!~C%Ro").
Qed.
Lemma xmem_agree : forall m0 mm, agree_out LF mem m0 -> agree_out LF mem (xmem m0 mm).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##vsp%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000Q19g005BS1;g005bS1<Q19Q1<O1O2S1=O1g015CS1>g016Pp,2spp,2P0g008aQ1<g00:9p,1c!sW%?p,2ZPp,1SO5S1@p,3memf1O3!s|$=Q!sn$7^S1AQ1;Q1<Q1<O2S1Bg00GBS1C!s9%!t5$g00DjS1D!uo51:S1E!s4$!uu$!s$04S1FQ1AQ1BQ!st-P0Q1?O4S1G!sB5ZPQ!t3,E!sz+S1HO1S1IO4S1J!s\2g00CmS1K!sd0!sU$LO1O2Q!s\%M!s\2Q!sW2LO1S1NO1S1OO2S1!s>%5O1S1QO4S1R!se71SQ1QO2S1S!sT$!xf$TO4!sQ;!t7%N!uH$!te%g00YDS1UQ1BO1O3S1VO3S1WO3S1XO3S1YO3S1ZO3S1[O3S1\!x0%g00EHS1]f3f0O2O3f1!x;$!x0%!yE%Q1>Q!sU'Q1]f5g00F`S1^Q1=!s[$2O3f0!sW09!s4$!s]19Q!sX$!uA'!sQ%f2f0O4!sj-g018>S1_Q!to-I6f:g00J>Q1P!{_$KHS1`g00LES1aQ!s%7g00Ld!yQ'S1b!s1,cg00MCS1df0!{?%eO3Q1SQ1`Q1bf3O2S1fQ!tN-f:Q1PQ1ef8g00Q1S1g!wC'!}X&hg00QYS1ip,1s!sy%jg00S:S1kg00COS1lQ1hO2S1mg00C3S1nQ1lQ!sW,Q1kQ1lg00SVS1oQ1h!sB-S1pO2!~0%!s+%S1qQ!sg&!sz$rg00T3S1sg00TOS1t!sf/f1O3pB0000i202HapB0120S1uQ1rQ1s!so'!t1/!sF$vg00U3S1w!zV-x!sT%!~`$2!s`'!s@$y!s4%g00UdS1z!sZ+!u/3{Q1g!tl$D!}E$!s%/!vj&|!s,%}O1S1~O1S20O2S21Q1m!t?&20!vM'Q!vH%!sH%!t9323!uW'!v,$20!v#,!uy&24!uy0!sh0!sF$5!t{-6O1S26O2S27!tY-6!tY3!sH$8!tY39!tY16!tY5:!tY18!tY3;!tY%g00VDS2<!y1+2=!t\-<!yd1!tb'!sT->!th3?!th1<!yJ3!tn'@!tn1>!tn3A!vI-7O1S2BO2S2C!tk-B!te3!sH$D!t_3E!t_1B!tY5F!tY1D!tY3G!tY-}O1S2HO2S2I!tY-H!tY3!sH$J!tY3K!tY1H!tY5L!tY1J!tY3MQ1w!#8d%QO2S2N!|N'2ZPO2Q!|D'Q1z!sL,!tT3O!xh+WbS2P!x:,Q!uH-P!xh9!sT-R!s~3S!uT1P!xh;T!uZ1R!uZ3UQ1<Q1Ug00YdS2VO1g00ZPS2WQ!s3&[NQ1<f!tS$Xg00\JS2YQ1<!sB$\hS2Zg00]LS2[!s;'^7S2\g00^VS2]Q2]g00_6S2^g00_VS2_Q!sQ&Q2\Q!sG$Q!sB$`:S2`!#=V$akS2a!tf$lO2S2bg00jZS2cg00aH!s>$3O2S2dO4g00c5S2eO7S2fg00cUS2gQ2]O1Q!t79Q!t2$Q!sz$bNS2hg00`eS2i!s<$dQ!tF&OO2O3S2jO4Q2eO7O8g00d7!sw,^O2S2kg00dYf0f2g00eKg00eeS2lg00fES2mO2g00feQ!s8$g?f0f2O2Q2mO3dg00gk!uW%f1O3O4S2ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xV$4!sr$kQ1lf0O2S2o!zW'Kf1!uC$S2!#8o04f0!#D;%4HZP0O2i257__arith!t-$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%Eg00NXS2qg00@PS2rQ1cQ2r!w-$KQ1Pg00DJS2s!#?y$Q2DO2i2F1n!we$FQ1jQ1qQ1uQ1vQ1xQ1{Q21Q23Q24Q25Q27Q29Q2:Q2;Q2=Q2?Q2@Q2AQ2CQ2EQ2FQ2GQ2IQ2KQ2LQ2MQ2NQ2OQ2QQ2SQ2TQ!}z'!}h$Q!}p&Q2XQ!}_&Q2Z!{q9!|0@!{x2!#Ia1|!#Bm'2tO1S2uO2O3Q!}Y$kAS2v!sc$!s`%hO2S2wQ11Q1~O1O3S2x!|e&Q!}bI!tX%j!sv'QO2S2yO3S2zQ2hQ!t:&wQ18O3S2{!}i+Q2kQ2n!x+$!ys%!yh%3!|@1Kf0Q2uO2Q22!#AJ%KQ2p!t4$!#:;2!|C11O!sv%!|,&!s+$!{o&!s+$!{Y&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!yz+Q2sQ1cO1S2|O2S2}!tn$eg00hdS2~Q1:Q1eO2S30g00iDS31Q1cQ!#GL'32O6Q2qQ!zy'g019RS33Q1\!t&%!sN$!v<%Fg01:aS34Q1FQ1[!sF$|Q34Q1GQ1Z!s5-JQ1Y!s5-MQ1X!s5%g01<6S35Q1PQ1QQ1W!sL&!{o~!{oG!y~@j!ye$!#8B&!yUFn!yU%1OO2S36Q36!yE$!y?,O!s_%!y8~!y8-PQ1PO2e!w$~!w$e!}g%z!w$QQ36!~S%37Q37!w%~!w%C2}!}>&!#Cn$eO7O5!s$%Q!|U,|O3eQ30Q32O6O9!#8G~!#8G]f!#6xIb!wv$!#8X'yO3S38!#6_M!#?o1!x3$9!#6R41Sp,3HS0!#6P~!#6P-S3:!#5`&b!#=[,SQ!#=V/!#5`$S3;!#=T~!#=T~!#=T9!#`+$2Q2tO!#`,/S3<!#=[%Q!#=8W38!t<'TO2O3S3=!yT$!#=#V3<!#=#039!s{$!#=#7!yS&!#<}~!#<}7SQ2sQ1bO1S3>O2S3?!#<}$S3@Q!#<{%fO2S3AQ31!#],&3B!#<q+!z7$!#3=%S!#<l1S3CQ!#<j+SQ3>!#<j,!s5+!#<j$!s5+!#<j$!s5+RQ1W!s5'5Q1SQ1TQ1V!s8&!#8r~!#8ra38Q2hQ!#3l'!#<tMQO2S3DQ3D!#8q-1S!#<s~!#<s3SQ1S!#<s~!#<se!}M%3=!#<sRD!}9$S3EQ3E!w$~!w$B3?!}3&1T!#<r1!#<t+SQ3>O3eS3FQ3AQ3B!#<w$!#iA0:!#iA73!s<$<f0O2!#iI&ei2G1!#eL$Gf0O1!#h#/8!#hE+1O2S3Gf6Q!#9R-3;Q!~m+3GO2S3H!~m&!sU$I!~m/3CQ3FQ3HQ3I!u#78!u#81Q2g!s0$!t}-H1oi2I1zn10112H01021112I0!#V&$Hi2J2md!s2$Jf1f0O2i2K1pn200112K01012112I12H!sK$Kf0O1f0!t_32!tI$=O1!tE$!t;2K0!#n2$@!sV-f!sP%i2L1!t#%Li2M2mm!s2$Mi2N2m!#]L$No").
Qed.
Lemma xmem_grows : forall m0 mm x, m0 x <> None -> xmem m0 mm x <> None.
Proof.
  intros m0 mm x H. destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; repeat apply wbytes_grows; exact H.
Qed.
Lemma xmem_msg_some : forall m0 md a, cell s6u_segs (xmem m0 (Some (md, Some a))) (ZP + 48) 8 (msg6_addr a).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##hIp%1p%2p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000g005bS1;Q1;g01=Jg007OS1<g00I6f2g00J>g00CmS1=p,2ZPg00DjS1>!tZ21:S1?Q!t]%!s$'S1@O2S1A!tT$KHS1Bg00LES1CQ!s%7g00Ld!sb,D!s1,Eg00MCS1Ff0O1O2O3Q1AQ1EQ!s7%Q1=p,1SQ1>!uU$S1GO2S1HQ1BQ1Df1O2S1Ig01>^Q1<f2!sa0g00Q1S1JQ!uF&!vl&Kg00QYS1Lp,1sO!sh$Mg00S:S1Ng00COS1OQ1KO2S1Pg00C3S1QQ1OQ!sW,Q1NQ1Og00SVS1RQ1K!sB-S1SO2!wD%!s+%S1TQ!sg&!sz$Ug00T3S1Vg00TOS1W!sf/f1O3pB0000i202HapB0120S1XQ1UQ1V!so'!t1/!sF$Yg00U3S1Z!vJ%!vB$[!sT%p,1SO2!s`'!s@$\!s4%g00UdS1]!sZ+!u/3^Q1J!tl$>Q1?!s%1!vj&_!s,%`O1S1aO1S1bO2S1cQ1P!t?'b!vM'Q!vH&!sH$d!t93e!uW'!v,%b!v#,!uy'f!uy1d!uy3g!t{-!|3$hO2S1i!tY-h!tY3!sH$j!tY3k!tY1h!tY5l!tY1j!tY3m!tY%g00VDS1n!y1,o!t\-n!yd1!tb'!sT-p!th3q!th1n!yJ3!tn'r!tn1p!tn3s!vI-7O1S1tO2S1u!tk-t!te3!sH$v!t_3w!t_1t!tY5x!tY1v!tY3y!tY-!y\$zO2S1{!tY-z!tY3!sH$|!tY3}!tY1z!tY5~!tY1|!tY220Q1Zp,2ZP!|4%21!|N'2ZPO2Q!|D'Q1]!sL,!tT222!xh+WbS23!x:+24!uH,!s=,!uN0!sT/5!s~36!uT0!sQ'!uZ427!uZ0!sn0!sF$8Q1;g00YDS29g00YdS2:O1g00ZPS2;Q!s3&[NS2<Q1;f!t[$=g00\JS2>Q1;!sE$\hS2?g00]LS2@!s;'^7S2Ag00^VS2BQ2Bg00_6S2Cg00_VS2DQ!sQ&Q2AQ!sG$Q!sB$`:S2E!tc%akS2FQ1;Q1OO2S2Gg00jZS2Hg00aHS2I!sA$3O2S2JO4g00c5S2KO7S2Lg00cUS2MQ2BO1Q!t:9Q!t5$Q!s}$bNS2Ng00`eS2O!s<$JQ!tI&@O2O3S2PO4Q2KO7O8g00d7!sw,CO2S2Qg00dYf0f2g00eKg00eeS2Rg00fES2SO2g00feQ!s8$g?f0f2O2Q2SO3dg00gk!uZ%f1O3O4S2Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xa$4!sr$NQ1Of0O2S2U!zb'=f1!uC$S2V!xr04f0!z|$p,4HZP0O2i257__arith!t-$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%ES2WQ1MQ1TQ1XQ1YQ1[Q1^Q1cQ1eQ1fQ1gQ1iQ1kQ1lQ1mQ1oQ1qQ1rQ1sQ1uQ1wQ1xQ1yQ1{Q1}Q1~Q20Q21Q22Q24Q26Q27Q!}K$Q29!}4$Q!}<&Q2=Q!}$&Q2?!{79!{N@!{>2!#CX/Q!#=N$O1O1S2XO1S2Y!{]%ZQ!|}$kAS2[!sf$!sc%KO2S2\Q11Q1aO1O3S2]!|-&Q!}'I!t[%P!sv'GO2S2^O3S2_Q2NQ!t:&\Q18O3S2`!}2+Q2QQ2T!wM$!y<%!y1%3!{a1=f0Q2YO2S2aQ1d!#@y%=Q2V!t7&b!#9m2!{j11O!s|%!{T&!s+$!{>&!s+$!{$&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!tf&1Ag00DJS2cQ1E!#8=$d!tp$eS2eO7Q2WQ2e!z0~!z0_L!x^JG!xE$!zA+!xY$f!xEN!#4v1!x5$g!x251Sp,3HS0!x0~!x00g00NXS2hg00@PS2iQ1DQ2i!xF'HQ2c!#L1$S2j!x@$i2F1n!uL$F!#3I~!#3I~!#3I9?!s/&2X!#Ow+!#3U$kO2S2lO3Q2HQ!#3,Xf!t?-4O1S2mO2S2nO3!yk$!~|XkO2!~y0gQ2mO2!~v8!yj&!~t~!~t9HQ2cQ1D!yU%o!~o%g00hdQ1:Q1IO2S2pg00iD!#RU&2qO6Q2hQ!zE'g00P=S2rQ1QQ2dQ1HO2S2s!s4$jQ1A!#F&$012Fp,5Hd_ZSg00O6!#FI$2Yp,1SQ2kO4Q!sh%!#Uf%Q2YO2!#PP$S2t!s?'!sQ%2!#G@%S2uQ2rQ!t:&o!t:&S2vf0Q2t!{_~!{_$p-0!xY$!{e4g00[!sA$!#FI$2O2f!s:$l!z=$O4S2w!|,aZ!zN$!#Em$!#V\%2S2x!{Y2g014;S2y!t/V_!#6D,x!#6D%z!t,&g014_!sc7f4O6S2{!|/Ei2G4__x!y'%Gi2H4__p!#E+$H!vs,1QQ2af1O2!y-&2bQ1=f2!#7:%|O2f3!|R1!s+$G!s+$Hf0!{D-!}#$A!yd%!yP$fAO!#CO$!|r~!|r%i2I1H!uP$If0O1Q2u!zT~!zTAQ!z4c!x}+l!#5g%J!#6b3!z&:{!t$HzQ!#6i'!#Ls'!ybD!yZ%!yR61=f1Q2kO2f0!yY$f3!#7%&|!y$%2V!#SK/!yW<A!z0$Q1H!yW~!yW=!yR,n2001000010211000!s'$i2J4Hse!#No$JQ2veQ2pQ2qO6O=g01@1Q1<g00EHf2g00F`S2}g005B!vD$9!#4?$2g00G!s8/f1Q2}Q1;f0O2O4O2O!#cd0O5ei2K1!#aY$Ki2L2md!s2$Li2M2m!#Ui$Mo").
Qed.
Lemma xmem_msg_keep : forall m0 mm v, match mm with Some (_, Some _) => False | _ => True end ->
  cell s6u_segs m0 (ZP + 48) 8 v -> cell s6u_segs (xmem m0 mm) (ZP + 48) 8 v.
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "##p1p%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000Q19g005BS1;g005bS1<Q19Q1<O1O2S1=O1Q!s8&=p-0f1Q1;Q!sI,p-0f0!s3%!s1$g01A9S1>g00T3S1?i202y1i212y2n10112000021012100S1@i221yi232y0n2001122000120123120S1AQ1?i242mm!sf%4!sf'200g01@1S1Bg007OS1Cf3g00CmS1Dp,2ZPg00DjS1E!vT21:S1FQ!vW%!s$'S1GO2S1Hg00LES1IQ!s%7g00Ld!sX,J!s1,Kf1O5!vC%!vI,0Q!u3$!u,5Q1BQ1Cg00EHS1Lf6f1O2Q1HQ1Kf4O5i253HmmpB1125f3!sy$!w9/!s|$BQ1CQ1Lf8g00F`S1MQ1=f1O2!so+6O5!sh&0!sb09!s4$@!sh,<Q!sc$g00GBS1N!sS-f3f1O4!sz-:!sz2>!s%$!uB&I6S1OQ1Of>g00J>S1PQ1H!z=$KHS1QQ1Kg00MCf2O1O2O3Q1PQ1Dp,1SQ1E!zT$S1RO2S1SO1Q1QQ1Jf5!sN%!tI$<O5f0n0100001!v`'Q1Lf=!u5%Q!u014!s<$<!v0$!u8/;O5epB0125i261a!s1$6f0O1Q1?g01=JQ1Cf;!sS&9Q1S!tY&2O2S1Tf7g00Q1S1UQ!yk&!}3&Vg00QYS1Wp,1s!|F%Xg00S:S1Yg00COS1ZQ1VO2S1[g00C3S1\Q1ZQ!sW,Q1YQ1Zg00SVS1]Q1V!sB-S1^O2!}c%!s+%S1_Q!sg&!sz$`!u4$0TOS1a!sa/f1O3pB0000i272H!ue%7S1bQ!sY$!sj'!t+/!sF$cg00U3S1d!we%!w]$e!sT%p,1SO2!s`'!s@$f!s4%g00UdS1g!sZ+!u&3hQ1U!tl$EQ1F!s%1!ve&i!s,%jO1S1kO1S1lO2S1mQ1[!t?'l!vH'Q!vC&!sH$n!t93o!uW'!v,%l!v#,!uy'p!uy1n!uy3q!t{-6O1S1rO2S1s!tY-r!tY3!sH$t!tY3u!tY1r!tY5v!tY1t!tY3w!tY%g00VDS1x!y+,y!t\-x!y_1!tb'!sT-z!th3{!th1x!yJ3!tn'|!tn1z!tn3}!vI-7O1S1~O2S20!tk-~!te3!sH$1!t_222!t_1~!tY423!tY0!sh0!sF$4!tY-jO1S25O2S26!tY,25!tY2!sH%7!tY38!tY025!tY59!tY17!tY3:Q1dp,2ZP!|4%2;!|N'2ZPO2Q!|D'Q1g!sL,!tT3<!xh+WbS2=!x:+2>!uH-=!xh8!sT/?!s~3@!uT1=!xh:2A!uZ1?!uZ3BQ1<g00YDS2Cg00YdS2DO1g00ZPS2EQ!s3&[NS2F!#73%S2Gg00\JS2HQ1<!sE$\hS2Ig00]LS2J!s;'^7S2Kg00^VS2LQ2Lg00_6S2Mg00_VS2NQ!sQ&Q2KQ!sG$Q!sB$`:S2O!tc%akS2PQ1<Q1ZO2S2Qg00jZS2Rg00aHS2S!sA$3O2S2TO4g00c5S2UO7S2Vg00cUS2WQ2LO1Q!t:9Q!t5$Q!s}$bNS2Xg00`eS2Y!s<$TQ!tI&GO2O3S2ZO4Q2UO7O8g00d7!sw,MO2S2[g00dYf0f2g00eKg00eeS2\g00fES2]O2g00feQ!s8$g?f0f2O2Q2]O3dg00gk!uZ%f1O3O4S2^i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xa$!#?L$YQ1Zf0O2S2!#9\'Df1!uC$S2`!xr0;f0!z|$p,4HZP0O2i2<7__arith!t-$<i2=7__sat65!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%70!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&3!s7$Ei2F!s7&4!s7$Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7%8!tx%LQ1XQ1_Q1bQ1cQ1eQ1hQ1mQ1oQ1pQ1qQ1sQ1uQ1vQ1wQ1yQ1{Q1|Q1}Q20Q22Q23Q24Q26Q28Q29Q2:Q2;Q2<Q2>Q2@Q2AQ!}H$Q2C!}1$Q!}9&Q2GQ!|}&Q2I!{49!{K@!{;2!#Gu/Q!#=K$O1O1S2aO1S2b!{Z%cQ!|z$kAS2d!sf$!sc%VO2S2eQ11Q1kO1O3S2f!|'&Q!}$I!t[%Z!sv'RO2S2gO3S2hQ2XQ!t:&eQ18O3S2i!}/+Q2[Q2^!wJ$!wr%!wg%:!{^1Df0Q2bO2S2jQ1n!#@v%DQ2`!t7&k!#9j2!{g1!sB$212<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!tf&1Hg00DJS2lQ1K!#8:$m!tp$e!y}~!y}_V!xSJQ!x:$!z6+!xN$n!x:N!#4h1!x&$o!x#51Sp,3HS0!w}~!w}0g00NXS2pg00@PS2qQ1JQ2q!x;'SQ2lf0!x5%r!x5$i2M1n!uL$M!#3>~!#3>~!#3>9F!s/&2a!#T1+!#3J$sO2S2tO3Q2RQ!~zYn!t?-4O1S2uO2S2vO3!yk$!~qXsO2!~n0oQ2uO2!~k8!yj&!~i~!~i9SQ2lQ1J!yU%w!~d%g00hdQ1:Q1TO2S2xg00iD!#R,&2yO6Q2pQ!zE'g00P=S2zQ1\Q2mQ1SO2S2{!s4$rQ1H!#Et$012Mp,5Hd_ZSg00O6!#F;$2bp,1SQ2sO4Q!sh%!#Yx%Q2bO2!#PB$S2|!s?'!sQ%2!#G2%S2}Q2zQ!t:&w!t:&S2~f0Q2|!{_~!{_$p-!#Wr$!{e4g00[!sA$!#F;$2O2f!s:$l!z=$O4S30!|,ac!zN$!#E_$!#VI%2S31!{Y2g014;S32!t/Vh!#6D+31!#6D$33!t,&g014_!sc7f4O6S34!|/Ei2N4__x!y'%Ni2O4__p!#Dv$O!vs,1\Q2jf1O2!y-&2kQ1Df2!#7:$35O2f3!|R1!s+$N!s+$Of0!{D-uO2!y1$!|q%2ZPfAO!#CA$!|r~!|r%i2P2H!#M+$Pf0O1Q2}!zU~!zUAQ!z5c!x~+t!#5h%T!#6c2!z':34!t$H3Q!#6j'!#Lf'!ycD!y[%!yS61Df1Q2sO2f0!yZ$f3!y%&35!#7&%`!#S>/!yX<H!z1$Q1S!yX~!yX=!yR,n20!#cL&211000!s'$i2Q4Hse!#Nb$QQ2~eQ2xQ2yO6O=!#cr+;!#cr72Q2W!#4B%!#cp,9!#cp,R1oi2S1z!#hX$R!tI%12S0!}e%Ri2T2md!s2$Tf1f0O2i2U1p!#kV%U01012112S12R!sK$U!#d`%f1!tj,5!tT$=O!#iA+3!tP+!tF2U00f1O1i2V1H!sG$V!tw'W1v!s1$W!s+$4i2X2m!}-%Xo").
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
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$Zip%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g00m9g005bS1:Q!s%'g00C3S1;g00COS1<f0O2g00kdS1=g007OS1>p,3LFXp,3DFXf6p,1Sp,2P0f5O7g01AVQ!sI1g00I6S1?Q!s%-f7g00J>S1@p,2ZP!ty$KHS1Ag00LES1BQ!s%7g00LdO1!s$%S1C!s1,Dg00CmS1Ep,2I0g01BkS1Ff5g01CHf2g00DjS1G!u|$S1HO2O2S1IO2S1JO2S1KO3S1LQ1@Q!sh$ZPQ1G!w3/1:S1MQ!w6%!t?%NO1S1OO2S1PO1Q1AQ1D!sb%P0f4O2S1QO2S1RO3S1S!s~0HO2S1T!sZ&Cg01CeS1UQ1E!tA$M!tA$!t6&Q1Fg01E<g00<hp,1sp,1cp,1rO3S1VO1S1WQ1IO2O2O1S1XO2S1YO3S1Z!u?3!y'$[O2S1\!tG'Q!tB37!tB/FXQ!t/%]f4!t-'^O2S1_O3S1`!t-'1S!vF-N!v;&2!v-'g00UdS1af3g00SVS1b!sT'!zv&cQ1af2!v1&d!wZ%eO2O3!yi+g01H3f6Q1eO2S1fQ1dg01IS!yw2Q1`!zC,6Q1eg011TS1g!sN4Z!sN0\Q1_Q!sL6S!sL0TQ1Y!sL7L!sL0PQ1R!sL5f7!sK-!wV&Kf0g00Q1S1hQ1cg00QYS1ip,1sO1O2S1jg00S:S1kQ1<Q1cO2S1lQ1;!s4$!sM+Q!sE&bQ1c!s=-S1mO2!~=%!s+%S1n!sb'!sp$og00T3S1pg00TOS1q!sf/f1O3pB0000i202HapB0120S1rQ1oQ1p!so'!t1/!sF$sg00U3S1t!y$%!x=$u!sT%p,1SO2!s`'!s@$v!s4'a!sU+!u&3wQ!v:$!z\'!s%/!yQ&x!s,%yO1S1zO1S1{O2S1|Q!vI,{!vC3!sH$}!t93~!uR'!v$%{!uz,!ut&20!ut1}!ut221!t{'[O2S22!tQ-[!tQ3!sH$3!tQ224!tQ1[!tQ55!tQ0!sh0!sF$6Q!yb'VDS27!x|+28!t\,!s=,!tb0!sT/9!th3:!th0!sQ'!tn5;!tn19!tn3<!x>-7O1S2=O2S2>!tk-=!te3!sH$?!t_3@!t_1=!tY5A!tY1?!tY3B!tY-yO1S2CO2S2D!tY-C!tY3!sH$E!tY3F!tY1C!tY5G!tY1E!tY3HQ1t!#8c,2I!|A'2ZPO2Q!|70!sL'!tT3J!xh+WbS2K!x:,L!uH-K!xh9!sT-M!s~3N!uT1K!xh;O!uZ1M!uZ3P!#?9$YDS2Qg00YdS2RO1g00ZPS2SQ!s3&[NS2TQ1:f!t[$Ug00\JS2VQ1:!sE$\hS2Wg00]LS2X!s;'^7S2Yg00^VS2ZQ2Zg00_6S2[g00_VS2\Q!sQ&Q2YQ!sG$Q!sB$`:S2]!tc%akS2^Q1:Q1<O2S2_g00jZS2`g00aHS2a!sA$3O2S2bO4g00c5S2cO7S2dg00cUS2eQ2ZO1Q!t:9Q!t5$Q!s}$bNS2fQ2bO4Q2cO7O8g00d7!s\,!~v$gg00dYf0f2g00eKg00eeS2hg00fES2iO2g00feQ!s8$g?f0f2O2Q2iO3dg00gk!u?%f1O3O4S2ji214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xF$4S2!su%kQ!#D/$S2!yb&f1!xO04S2mf0!#;%$3HS0O2i257__arith!t#$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%ES2nQ1jQ1nQ1rQ1sQ1uQ1wQ1|Q1~Q20Q21Q22Q24Q25Q26Q28Q2:Q2;Q2<Q2>Q2@Q2AQ2BQ2DQ2FQ2GQ2HQ2IQ2JQ2LQ2NQ2OQ!}%$Q2Q!|j$Q!|r&Q2UQ!|^&Q2W!zm9!{+>g00`eS2o!t$$bQ!|D&!#GH+!#Dr&!s%2x!#GU'2p!s1'!s7'qO2O3S2rQ!|~$kAS2s!t+$!t%%cO2S2tQ11Q1zO1O3S2u!|J&Q!}+IrQ2fQ!sy&tQ18O3S2v!}5+Q2gQ2j!wW$!yF%!y;%3!{d%!{a'Ef0Q2qO2S2wQ1}!#@T%Ef1!s;&x!#9T24!{q-!|6$212!{[&!s+$!{E&!s+$!{/&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!tc%p,1Sg012lO2S2y!tg$eS2z!z$~!z$%2kQ!~`%2ZPp,4HZP0O2S2{!tj$!ur~!ur%g00NXS2|g00@PS2}Q1DQ2}!v0'2ZPg00DJS2~f0O1O2S30!v8$i2F1n!xY$F!}A~!}AzQ!}<52pO1S3!uW$2O3Q2`Q!|<+S33!|?J!s|2HO2S34O3S35!|X$!|JW31O2!|G$S36!|J+!t$%7!|J8!y[+!uB$!yC%!|O~!|O12ZPQ2~Q1DO1S39O2S3:!|V%g00hdS3;Q19Q1KO2S3<g00iDS3=Q1DQ1JO2S3>O6Q2|Q!zB'g00P=S3?Q1;Q2y!#CX%S3@Q1;Q30!#M'$O2!zB%p,5Hd_ZSg00O!#P2%31p,1SQ2qO4S3AQ!sn%!ts'31O2!sh%S3B!~],!#4D$3C!t;+DQ3?Q3D!tA$:!sW'EO2S3Ff0Q3B!{b~!{b$p-0!x|$!{h4g00[!sA$!#Cz$2O2f!s:$l!z[$O4S3G!|0g!#CF$!#Vl%2S3HQ!|,%!#Bg,S3I!|,'g014;S3J!#De814_!s?7f4O6S3K!t]G3HQ!|^%L!tP0!|`Ei2G4__x!yC%Gi2H4__p!#C-$H!w%,!|m'31O2f0O2S3MQ3?f3!s?&!#Y[%3Nf1!#Jb/124!s+$G!s+$Hf0Q3D!}>&1SfAO!#AQ$!}:~!}:%i2I2H!#Jr$If0O1!zu$!z\~!z\?Q!z<crQ2fQ3H!yy+O!#7$'!yt9Q3OQ3K!xwE!xo%!xg62wf!{G$P!#3/%2x!|b$3!xV@1;Q1T!~t%!x_~!x_;!xY,n20010!s#$211000!s'$i2J4Hse!#Kr$JQ3FeQ3?Q3@Q3EO2eQ3<Q3>O6O?Q2nQ!#@u~!#@u%!#=\Xd!#<iI_!~p$!#<o1OO2S3QO3S3R!#<iM!#Nf&!#<Z%!sk$S!xv1Q!#B|~!#B|-!#;V-!#45$Q1PQ!#Bk+T!#>B%!#Bf~!#Bf`!#AsP3RQ34!#9W%!#AeN!#AS&Q3!#d;$!#AQ3Q!#AA~!#AA4Q1PQ!#A7$U!#A7$Q!#A2%RO2S3VQ!#A,%QO2S3W!#A,0!#4/&yQ1PO2S3XQ1;Q3T!#@~8Q!#@h$3BQ!#@9$1;Q3C!s_&Y!s4$U!#@D&ZO2S3[!#@D~!#@DD!#8fE!#?4+!#89;!#>jG!#>p+!~_$\!yn,!#>uL!#8|8!#>T/!#>W%OO2S3]!z9$!#>\DY!#8{~!#8{C!#>V~!#>Ve!#>%D!#>xF\!#X8&!#>S\!#>I,Q3]!#>JG!~U$1H!#Jy&!#>R~!#>RL1!#>R-!sL$JQ3[!#>J$XQ3ZO2eQ3VQ3W!#>J~!#>J~!#>J835!#>1V37!#>#~!#>#EC!#>#,T!#>#,^!#>#~!#>#~!#>#:5!#d0,4O1S3_O2S3`!#>:_7Q3_!#>:~!#>:JTQ2~Q1CO1S3aO2S3b!#>B0YO2S3cQ3=Q1CQ1XO2S3d!#>B+C!#>B0TO2S3eQ1;Q3^!#>BO!s_$f!s4$b!#>B&gO2S3h!#>B~!#>B~!#>BS3LQ!yh+!#>4p3N!z%$!#>&Df!#>&~!#>&~!#>&~!#>&pL!#>&qN!#>&JT!xr$!#>&~!#>&gh!#>&$eQ3gO2eQ3cQ3d!#UN~!#UN~!#UNH[O2S3iO3S3j!#UN\!sk$k!#>M~!#>MQ\!#>M,l!#>M~!#>M~!#>M:jQ!#>:ak!#>:~!#>:M\Q!#>2$m!#>20_O2S3n!#>2&^O2S3o!#>2;\O2S3pQ1;Q3l!#>2O!s_$q!s4$m!#>2&rO2S3s!#UN~!#UN~!#UN]!~_$t!#>@z!#UN$[O2S3u!#>JIq!#>J~!#>J~!#>J~!#>Jpt!#>Jqu!#>JJ\!#>J~!#>Jls!#>J$pQ3rO2eQ3nQ3o!#>J+O;!s-+1=!$V?31Jhf7!uR+p,2I0p,2P0Q1WQ1]f5f4f3f2O;p!$PG,L:Q1fQ1dO2O7ei2K1H!tx$Ki2L2Hb!s2$Li2M4bits!s4$Mi2N4hold!s4$Ni2O4fout!s4$Oi2P3fi!$,M$Pi2Q2s!#wj$Qi2R1m!s1$Ro").
Qed.
Lemma exit_zs : forall m fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits / 8 <= fin ->
  cell s6u_segs (EXM m fin fout hold bits) (ZP + 0) 8 (I0 + (fin - bits / 8))
  /\ cell s6u_segs (EXM m fin fout hold bits) (ZP + 8) 4 (wrap32 (5 + (x_last X - (fin - bits / 8))))
  /\ cell s6u_segs (EXM m fin fout hold bits) (ZP + 24) 8 (P0 + fout)
  /\ cell s6u_segs (EXM m fin fout hold bits) (ZP + 32) 4 (wrap32 (257 + (x_end X - fout))).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#%}]p%1p%2p%3p%4p%5p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000S1:g005bS1;Q!s%'g00BXS1<g00C3S1=g00COS1>f2O2Q1=f2g008aS1?!sR%:9p,1cO1O2O!sG$<Q1=Q1>f4!sT%4Q!sO&1MZ!sO8g01CHS1@!s~$DjS1A!tu$S1BO2S1C!sl$Q1Cf5O2O2g00NXS1DQ1;p,2ZP!u$$<g01@1S1Eg007OS1Fg00I6S1GQ!s%1f8g00J>S1H!sb$!v9$KHS1Ig00LES1JQ!s%7g00LdO1!s$%S1K!s1,Lg00CmS1Mp,2I0g01BkS1Nf7Q1@f4Q1BO2O2S1OO2S1PO2O3S1QQ1HQ!sV$ZPQ1A!x9/1:S1RQ!x<'S!s,%TO1S1UO2S1VO1S1WQ1IQ1L!sh%P0f6O2S1XO2O3!s~0!vW$YO1S1Z!sW$Kg01CeS1[Q1M!tD$R!tD$3!u>'\Q1Ng01E<g00<hp,1sp,1cp,1rO3S1]O1S1^Q1O!w~$1S1_!t?4AQ!z1%`O2S1aO1S1b!tG%Q!tB37!tB'c!tB%FXQ!t/%df6!t-'e!t-/1S!vF-T!sd'fO2S1gO1S1h!v1%g00UdS1if5g00SVS1j!s]'!vo&kQ1i!w[&S1l!zA%!t4:2!t{$S!xV'O1S1mO2S1nO1S1o!uO'l!x@%pf0!wX$PO5!{8$EQ1FQ1pQ1Y!sL$_!s=3V!sT$XO5!s:-a!sQ$eO!{H$O2i201zpB0120g01O9S1q!sS'!{847Q!{3+!y2/I0Q1Nf6Q1@f3!zG+rO2S1s!u,%tQ!yc45O2S1uO2S1vO3S1wQ!yT'!x3'\Q1NQ1^Q1r!wp'xO2S1yO3S1zQ!xa3c!sT$d!}m%O1S1{O2S1|O3S1}Q!w}'!w[&jQ!wf%!tz%S1~!u#$20O2S21O3S22Q!w?,~O2S23O3S24!z=&LQ1s!w-/24!wE'xO5S2!s@2!wH%uO5S26!s=-!wK%{O5S27O2S28O2g01=JS29!sI$2!t;-Q1nQ23Q!s@%1}!s@0gQ21!s@'z!s@0aQ1|!s@'w!s@0YQ1y!s@'t!s@0VQ1vg00feS2:Q1;!}%,>O2S2!#5Z$O3g01OTS2<Q1:!#7:$@PS2=Q1;p-0i211vpB1121i221w!s1$2S2>i231a!s4$3S2?Q2:Q1:O1S2@g01POS2AQ1;Q2>!s?$;O1Q2AQ!sz'!su%Q2:Q2=!s@%!s=$!sQ'g01Q6p-0!s%%g01QTS2BO4S2CO4S2DO4S2EO4S2F!wF%O1Q2<g00ZPS2Gg01R2S2HO1Q1:Q2?!#:F%2I!t=$GQ2H!}I$2J!tE$:Q2?Q2@Q2FO4S2KQ1Eg01S1!sO'Q2I!sf'L!u7$!s=+Q2JQ2KO4S2Mg01S^Q2LQ!s1$TTS2N!sO0KQ2N!t8'F!s2$!v6%EQ2N!v14D!sG%!v+$Cg01UK!s1$Bg01V<O3O4!s$+3Q1EO4Q1Fg01VmS2O!tC+1FO2O8Q1QQ2O!xA$QO!z<&2;g01WY!tP$!w2+XD!wg&!x}%f0O6!yU$LQ2O!tn$LO2Q1PQ1P!sv$;Q1PO2OAi245lemmapB0124g01Y3S2P!#3T'!#<R0!#4-$Q!#5D+!#4O'>^S2QQ1Ff7!zx-g00Q1S2RQ1kg00QYS2Sp,1sO1O2S2Tg00S:S2UQ1>Q1kO2S2V!#>J$Q!sM,Q!sE&!~z$!sd/WO2!xB%!xH'X!sb&!sp%Yg00T3S2Zg00TOS2[!sf/f1O3pB0000i252H!uq%5S2\Q2YQ2Z!tS'!t1/!sF$]g01YTS2^f5!#4Q$2_!#@t%5!#@-%>!s>&`!s4'@f7!#6x%!t|1ag00U3S2b!#9l$!s[$c!s[%p,1SO2Q!sj,i!sJ+!sl3dQ!vz$!#<H&!s%/!#;7$2e!s,%fO1S2gO1S2hO2S2iQ!w1,h!w'3!sH$j!t93k!v:&!vh&h!vb,!v\'l!v\1j!v\3m!t{'`O2S2n!tQ,1`!tQ2!sH%o!tQ3p!tQ01`!tQ5q!tQ1o!tQ3rQ!zJ'VDS2s!yd,t!v/-s!z:9!sT-u!th3v!v;1s!y}3!tn'w!tn1u!tn3x!x>-7O1S2yO2S2z!tk-y!te3!sH${!t_3|!t_1y!tY5}!tY1{!tY3~!tY,!yT$30O2S31!tY,30!tY2!sH%!zb333!tY030!tY434!tY0!sh0!sF$5Q2b!#FR,36!|6'2ZP!|73!sL'!tT37!xh+WbS38!x:+39!uH-8!xh8!sT/:!s~3;!uT18!xh:3<!uZ1:!uZ3=!#=H$YDS3>g00YdS3?O1Q2GQ3?O1g00[NS3@Q1;f!tV$Ag00\JS3B!#8L%0\hS3Cg00]LS3D!s;'^7S3Eg00^VS3FQ3Fg00_6S3Gg00_VS3HQ!sQ&Q3EQ!sG$Q!sB$`:S3I!t^%akS3JQ1;!#?P$3Kg00jZS3Lg00aHS3M!sA$3O2S3NO4g00c5S3OO7S3Pg00cUS3QQ3FO1Q!t:9Q!t5$Q!s}$bNS3RQ3NO4Q3OO7O8g00d7!s\,GO2S3Sg00dYf0f2g00eKg00eeS3Tg00fES3UO2Q2:Q!s6$g?f0f2O2Q3UO3dg00gk!u=%f1O3O4S3Vi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!x?$9Q1;!y:%f!{[$W!xF%f1!xE09f0!zO$p,4HZP!sO$Xi2:7__arith!s~$:i2;7__sat65!s7$;i2<!s7&6!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%70!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&4!s7$Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7%8!tx%Ji2K!s7&!tx%KS3YQ2TQ2XQ2\Q2]Q2_Q2aQ2cQ2dQ2iQ2kQ2lQ2mQ2nQ2pQ2qQ2rQ2tQ2vQ2wQ2xQ2zQ2|Q2}Q2~Q31Q33Q34Q35Q36Q37Q39Q3;Q3<Q!}8$Q3>Q!}-/Q3AQ!|r&Q3C!{%9!{@>g00`eS3Z!t$$NQ!|X&!#Pp-2Q!#=8$O1O1S3[O1S3\O2O3S3]Q!|t$kAS3^!sf$!sc%kO2S3_Q11Q2gO1O3S3`!|@&S3aQ!|}I!t^2BO2S3bO3S3cQ3RQ!t=&_Q18O3S3d!}G+Q3SQ3V!w[$!x^%!xS%8!{x1Mf0Q3\O2S3eQ2jO2S3f!|'$Mf1!t9&g!#9d2!|611O2S3!|'&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!tn%!tQ$g00DJS3iQ1LO1S3!u6$k!t~$eS3lO7Q2;Q!#GC'O6O2Q3YQ3l!z_~!z_eP!y,JK!xl$!y32U!zL%m!xtN!#5d&!xb&UO2S3n!x_1Q3X!s\$!xO~!xO/S3oQ1D!#Ls$!s+$=Q1MQ1VQ3if0!#=o$p!xS$i2L1n!u@$L!xA~!xAe!~HQmQ!~=%q!xO$!~/O!}r'Q3n!}s&r!}s4Q!}c~!}c<!x'$!}T$s!}T'tg00hdS3uQ19Q1vO2S3vg00iDS3w!#[2%2S3xO6!xy/g00P=S3yQ1=Q3kQ1VO2S3z!s4$p!#E6%O2!y#~!y#Rg014;S3{!#:$SQ!#8&%!}~'!sSB!y@%!#Bj'7!y@Fy!#84%0!y?&|!s3&!~]$}!#R}%MQ3}!sF&~f0!#Ht%!#8O+O!#>1$!y`~!y`03yQ!xZ&s!xZ+eQ3vQ3xO6O=!#8%~!#8%~!#8%;c!#7kV3g!#7a~!#7aD40!}f'K!#7a,Y!#7a+41!#4A%!#7\~!#7\~!#7\9c!#D^,4O1S42O2S43O3S44!#7o]gQ!so%5!#7o~!#7oNYQ3iQ1KO1S46O2S47!#7w%48Q!#7r%yO2S49Q3w!#l;%2S4:O6S4;!y00!#7k+YO2S4<Q1=Q41!#7k~!#7kYQ!#7f]c!#7fG!y7&!#7fT3|Q3|!#7R+|!yB&=!#7R~!#7RK!xA&7!#7R,49Q4:!#7R~!#7R~!#7R?!#HU1`O2O3S4>!#HU\`O2S4?!#7r~!#7rE@!#7r6a!#7r,A!#7r~!#7r~!#7r?4>Q!#7_$B!#7_\4?!}C&C!#7_~!#7_NaQ!#7W$D!#7W&E!#7W&|O2S4F!#7W&{O2S4GO6S4H!#7W9aO2S4I!~<$A!#7W~!#7W~!#7W8!}h+!#7WAB!#7W\!#H5$!~=$J!#7a'4J!yD&K!#7a~!#7aL!xK%D!#7a-FQ4G!#7a~!#7a~!#7aNfO2S4LO3S4M!#7d\!sk$N!#^t41Sp,3HS0O2S4O!sj$!#7r~!#7r/P!#YI6g!#7r,Q!#7r~!#7rn!#d[N!$8,1!s/$3[!$83+O1O1S4RO2S4SO3Q3LQ!#ew+4T!#9'OMQ3bO3!#9$S!#e[&4RO2!#eX$4U!~t'NQ1BO2!#eV7!y`&!x$$!t-%!#9E~!#9E5g!#Zo$4W!#9E$!#9B%2!t_$XQ!#Zb$2!{O$YO6S4Z!z=0!#9B+gO2S4[Q1=Q4Q!#9B1p,5Hd_ZSg00O6!#xy$3\p,1SQ4RO4S4\!#Wl'!sC'O2!$&k$S4]!s?'!sT%!$0W$O2S4^Q3yQ!t?&W!t?+S4_f0Q4]!{^1^f8!#XL$4!#zQ%f8!#z^/@f:!#z[64!|;xp-0!{8$!|A4g00[!sA$!#yf$2O2f!s:$l!zn$O4S4b!|aa]!{:$!#y2$!$B9%2S4!#LI&S4d!|5,!#M@\!|R%cQ!#6y$e!t'&g014_!sc7f4O6S4f!|qEi2M4__x!yi%Mi2N4__p!#xd$N!vq,1=Q3ef!uN$g!z['gQ1Mf2!#7r%hO2f3!}<1!s+$M!s+$Nf0!{},!yH%!$$j$!zO%!s1$fBO!#w?$!}^~!}^/i2O1H!u^$Of0O1Q4^!{C04`Q!zf~!zf7Q!zFc!y9+S!#6e%!#B^&S4j!zAC4f!t'He!#kA$4k!#Cf1!y|C!yt%!yl61Mf1Q4RO2f0O2S4lQ3yf3!#8,&h!yB&mf1!#3K/!ys9YQ1g!yf~!yfC!ya,n2001000010211000!s'$i2P4Hse!$&l$PQ4_eQ4XQ4Y!#Db~!#Db~!#DbNmO2S4nO3S4o!#Db\!sk$p!#P91!#DT~!#DT6q!#UH6n!#DT,r!#DT~!#DTm!#CCQoQ43!#CCU!#C1+pQ42!#C15Q!#B{~!#B{<n!#UB%s!#B{03O2S4t!#U?&~O2S4uO6S4v!#U?9nO2S4wQ1=Q4r!#B{9Q!#Be$4]Q!#B9%!sU%!#qX+S4x!#B94!#9t~!#9t[!#@Wq!~n$y!#VN&!#@:F!#9<8!#?x4mO2S4z!#?xJn!#VY%{!#?x~!#?xF!#?s~!#?su!#?;ky!#b+%|!#?;g!#?&1z!xL&}!#?&Jn!#?&~!#?&a!sL$PQ4xeQ4tQ4uO6O=Q1qQ25Q28!$^i%22!$`u'!$_w1!s>-!$_u/!s>-!$_s$Q!$_s$!s>,40Q48O7!s-%Q4@Q!#d%747!#d%%~!s4$AQ1Y!#d#~!#d#~!#d#,!#t'$!#d#Pc!#d#S4=Q!#cu&4KQ3|!#ck~!#ckJ!x5%D!x5&!#ci-!xv&PQ!#W]747!#W]$5!|b$4Q!xv0!#;^:!sS&W!sS&S51!#;\~!#;\~!#;\P!yu&e!#;Nm45Q!#T>H4i!w4$!#;7~!#;7~!#;7~!#;7x!#S>%c!#;%l4mQ3g!#:wEMQ1Y!#;P$52!#S-~!#S-d!sL$PQ51!#R~-!#3w%qQ!#HY747!#HY$5!v1%r!#3wH!sS%s!#3w'4!#3w~!#3w~!#3wWy!#3wq!#H=G4{!#3w~!#3w~!#3w~!#3w~|!#3ws}!#3wG52!#Gp~!#Gpk54!#Gp26Q27!#Gp,!%%M%!#Gp3!s>+!#Gp1!s>+!%$e/!s>-!%$c$!#H0$t!s>,3oQ3tO7!s-%Q40Q!$=d8!#4\$S55!wQ$1Q1V!#H0~!#H0~!#H0,!$Mu%!$=bOm!#H0S3~!$=b'4=Q3}!#H0~!#H0I!x5&7!x5&!$=V/!xv%!#N$93s!#N$$56!sg$A!xv~!xv~!xv9!#N$P!xvX!#N$-!xv~!xvM!x5%D!xv,!$2k+!xv%!#N$93s!#N$%7!sg$Q!xv0!#A/;!sS%W!sS&S58!#b^~!#b^~!#b^Qq!#N$s3r!#N$MV!#N$~!#N$~!#N$~!#N$~!~}0!#N$gn!#N$HV!#zV$59!#N$~!#N$l8!#z$/!#3w$!#N$93s!#N$%:Q!#N$%!#3wF!sS%s!#3w';!#3w~!#3w~!#3wWy!#3wq!#N$KV!#N$~!#N$~!#N$~!#N$~!#3wq}!#3wG59!#N$~!#N$l;!#N$-!#Mw+!%P/%!#Mw3!s>+!#Mw$Q!#Mw&!s>'4@Q4EO7!s-%!#hY<D!#AW%<!#AW&a!#4^E<!#AW&!sS$S5=!#[`~!#[`~!#[`QB!#hYtC!#AWMa!#AW~!#AW~!#AW~!#AW~!#N',!#AWh4?!#AWHa!#hY%>!#AW~!#AWl=!#hY/!#3w$!#hY:D!#AW%?!#AW&!#3wF?!#AW&!#3w%@!#3w~!#3w~!#3wWy!#3wq!#AWKa!#AW~!#AW~!#AW~!#AW~!#3wq}!#3wG5>!#AW~!#AWl@!#AW,!%cS$!%AT1!%k7'g01Jh!%aO%!uM&I0p,2P0Q1^Q1df6f5f4f3O;S5AQ2;Q!%l:35A!%l:,!s=1!%l7'!s:-!%l4'O2O2O2ei2Q2Hb!uO$Qi2R3Hfi!s3$Ri2S3Hfo!s3$Si2T4bits!s4$Ti2U4hold!s4$Ui2V4fout!s4$Vi2W3fi!%>h$Wi2X1m!s1$Xo").
Qed.
Lemma exit_agree : forall m fin fout hold bits, agree_out LF mem m -> agree_out LF mem (EXM m fin fout hold bits).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$n<p%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005bS1:Q!s%'g015CS1;g016Pp,2spp,2P0g008a!sE$0:9p,1cO1O2S1<p,2ZPp,1SO5S1=p,3memf4O3g018>S1>g017^S1?g005B!t0%O2S1@g00GBS1A!s9%!t6$g00DjS1B!u\51:S1C!s4$!ub&DO1!s$-4S1EQ1?Q1@Q!sw-P0Q1<O4S1F!sB5ZPQ!t6,C!s}+GO1S1HO1S1IO4S1J!s_2g00CmS1K!sg0!sU$LO1S1MO2S1NQ!sb%O!sb2Q!s]2!sX$PO1O2!s8$5O1S1QO4S1R!s_71SQ1Q!sQ&!xV$SO4S1T!sQ;!t1%P!uK%UO2S1V!te$g00YDS1WQ1@O1S1XO3S1YO3S1ZO3S1[O3S1\O3S1]O3S1^O3S1_!x@%g00I6S1`Q!s%-f5g00J>S1a!uO$!y~$KHS1bg00LES1cQ!s%7g00Ld!x$'S1!s1-e!vA%I0g01BkS1ff4g01CHf1!ur$O2S1gO2S1hO2S1iO3S1jQ1aQ1NO1Q1bQ!sf'P0f3O2S1kO2S1lO3S1m!sM$!wE'QO2S1n!sZ&dg01CeS1oQ1K!vU$DO1Q1fg01E<g00<hp,1sp,1cp,1rO3S1pO1S1qQ1gO2O2O1S1rO2S1sO3S1t!t50BQ!};%uO2S1v!t='Q!t8,!{6%7!ut%!tB%FXQ!t/%wf3!t-'xO2S1yO3S1z!t-$V!ud'g00UdS1{f2g00SVS1|!xf'!{3&}Q1{!vZ&S1~!v_$20O2S21O3!y@2!{n+G!|d,S2!sX$3!u/'~O2S24Q1>Q!y''Q1zQ1VQ21!s;1tQ1vQ1y!s;1mQ1nQ1s!s;1jQ1NQ1l!s;/f5!v^&if0g00Q1S25Q1}g00QYS26p,1sO1O2S27g00S:S28g00COS29Q1}O2S2!}[$3S2;Q29Q!sW,Q28Q29Q1|Q1}!s=-S2<O2!#5_$!s+%S2=Q!sb%!su%>g00T3S2?g00TOS2@!sf/f1O3pB0000i202HapB0120S2AQ2>Q2?!so&!t10!sF$Bg00U3S2C!~7+S2D!sT%p,1SO2!tQ'!s@$E!s4'{!sU+!u&3FQ!vD$!yn'!s%/!x{%2!xG$S2HO1S2IO1S2JO2S2KQ2:!tt'J!vC3!sH$L!t93M!uR'!v$%J!uz,!ut'N!ut1L!ut3O!t{'uO2S2P!tQ,1u!tQ2!sH%Q!tQ3R!tQ01u!tQ5S!tQ1Q!tQ3TQ!yl'VDS2U!x|,V!v/-U!yR9!sT-W!th3X!v;1U!y=3!tn'Y!tn1W!tn3Z!x>-7O1S2[O2S2\!tk-[!te3!sH$]!t_3^!t_1[!tY5_!tY1]!tY3`!tY,!yT%aO2S2b!tY-a!tY3!sH$c!tY3d!tY1a!tY5e!tY1c!tY3fQ2C!#7k,2g!|A'2ZPO2Q!|70!sL'!tT3h!xh+WbS2i!x:,j!uH-i!xh9!sT-k!s~3l!uT1i!xh;m!uZ1k!uZ3nQ1:Q1Wg00YdS2oO1g00ZPS2pQ!s3&[NQ1:f!tS$qg00\JS2rQ1:!sB$\hS2sg00]LS2t!s;'^7S2ug00^VS2vQ2vg00_6S2wg00_VS2xQ!sQ&Q2uQ!sG$Q!sB$`:S2y!#A&$akS2zQ1:Q29O2S2{g00jZS2|g00aH!t~$3O2S2}O4g00c5S2~O7S30g00cUS31Q2vO1Q!t79Q!t2$Q!sz$bNS32Q2}O4Q2~O7O8g00d7!s\,wO2S33g00dYf0f2g00eKg00eeS34g00fES35O2g00feQ!s8$g?f0f2O2Q35O3dg00gk!u<%f1O3O4S36i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!x;$4!sr$8Q29f0O2S37!xB%f1!xA04f0!#GH%4HZP!sO$8i257__arith!s~$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%Eg00NXS39g00@PS3:Q1eQ3!}T$!#B=%g00DJS3;f0!}\%]O2i2F1n!w_$FQ27Q2=Q2AQ2BQ2DQ2FQ2KQ2MQ2NQ2OQ2PQ2RQ2SQ2TQ2VQ2XQ2YQ2ZQ2\Q2^Q2_Q2`Q2bQ2dQ2eQ2fQ2gQ2hQ2jQ2lQ2mQ!}Y'!}G$Q!}O&Q2qQ!}>&Q2s!{P9!{g>g00`eS3<!yi$}Q!||%!#Lw12!#Bz'S3=O1S3>O2O3Q!}=$kAS3?!sc$!s`%}O2S3@Q11Q2IO1O3S3A!|d&S3BQ!}IH!t[3QO2S3CO3S3DQ32Q!t=%3@Q18O3S3E!}k+Q33Q3!xz%!y}%!yr%3!|B01Kf0Q3>O2Q2LO2S3F!xJ%!#F+&3G!#:#2!|U11O2S3H!s~$!|?&!s+$!|%&!s+$!{k&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!z4-Q3;Q1eO1S3IO2S3J!ts$eg00hdS3KQ19Q1iO2S3Lg00iDS3MQ1eQ1hO2S3NO6Q39Q!{1'g019RS3OQ1_!t$'!{1$!vD%Fg01:aS3PQ1EQ1^!sH&IQ3PQ1FQ1]!s7'g01<6S3Q!#;4%IQ1\!sR+!{i~!{iG!#8;?}Q!#86-!yGF;f0f0!x~$!xx,O!sS%!xn~!xn+!z8&2ZPO2e!vx~!vxd!}Q&!}p2!zk$RO3S3S!w9N!}Z%!}E%T!s3&!sp$U!wO~!wOBQ3J!#Sg+!t[$VO2eO7O5O5Q!|\/IO3eQ3LQ3NO6O9!#8^~!#8^\30!#7/H2{!xC7MO2O3S3W!#6vM!#@0&!#6g%MO2S3X!#6d0Q3!w{%!x;~!x;&!#5c,!z'%Q1NQ!#=g/!#=b~!#=bb!#<3P3WQ!#<$$Y!x8$!#;rN!#;`&Q3X!#a7$!#;^2Q!#;N~!#;N4!wl$!}0$Z!#;D$Q!#;?%lO2S3[Q!#;:%kO2S3\!#;:0!}W%!xU-!#;3%Q!#;-&!t&%!#;+'!s5-JQ1\!s5'QQ1NQ1IQ1[!s8&!#76~!#76bW!x_$W!#6uT!}S$]Q3]!#6k~!#6kA1NQ1N!#;8~!#;8fY!#5s+3WQ!#;,$^!w6QQ3]!#j{%!s1%!{E$_!#;+~!#;+BZ!|x&!tY%`!#;&'!#;+&!}<&3eQ3[Q3\!#;&~!#;&~!#;&3D!#:lV3G!#:b~!#:bEd!#:b,n!#:b~!#:b~!#:bCD!#?`&SO2S3aO3S3b!#:m]G!so$!#:m~!#:mHnQ3;Q1dO1S3cO2S3d!#:u0sO2S3eQ3MQ1dQ1rO2S3f!#:u+d!#:u,n!#:u<nQ3c!#:u,!s5%!#Nt-!s:&!#Nr~!#Nrg!}W+!#NrHQ3T!#Ns~!#NsEQ1n!#:_~!#:_f!|S%!#NXQQ3T!|N%!#NL~!#NLDdQ!#N?3!{1%O3eQ3eQ3f!#N=~!#N=~!#N=Bu!#N=$g!#N=\uO2S3h!#:Y~!#:YQv!#:Y~!#:Y~!#:YCgQ!#:N$i!#:N]h!#:N~!#:NMvQ!#:F$j!#:F0yO2S3k!#:F&xO2S3l!#:F8v!#:F<v!#:F0!s5+!#N=$!s5%!#N=-v!#:S~!#:Se!#N=%g!#6ZN3]!#N@%!}V$m!#N=~!#N=Ev!#:\~!#:\f!|a%!#N/Sm!#:\%!#M|~!#M|CjQ!#Mq7v!#:^&kQ3l!#:^~!#:^~!#:^BU!#:^$n!#:^\UO2S3oO!#q[31Sp,3HS0O2S3!#|4$!#b'~!#b';V!#:l~!#:lp!#w,O!$<^1!s/$3=O!$FL-1S3q!#xi%Q!#xF,r!#;zOn!#c9%s!#;zS!#x,'q!#x,'t!~V'o!#cK8!yN-1O2S3u!sz$!#<B~!#<B/V!#cY%v!#<B/2!tY$w!#cY%2!{7$x!#cY8V!#<B<V!#cY0V!#cY0!s5+OQ1[!s5-RQ1Z!s5-TQ1Y!s5'QQ1VQ1IQ1X!s8&!#8m~!#8mbn!yT$n!#d-TUO2S3yQ3y!#8o-1S!#<n~!#<n3VQ1V!#<n~!#<nfs!#d,,n!#d,%z!#<|Ry!#d,+y!#bR%{!w>~!w>B3v!}K&!tX%|!#=9,!#=?0V!#d2&wQ3x!#=?~!#=?~!#=?A22!#=?$}!#=?[22O2S3~!#K}2!#=1~!#=15!#Pw,23!#Pw~!#Pwq!#;{P}!#Pw$40!#PwT!#;i'~!#Pw:!#;[~!#;[423!#Pw$41!#;[04O2S42!#Pw&~O2S43!#Pw7!xU,!#;[3!t&$!#;[+!s5,JQ1\!s5-OQ1[!s5-RQ1Z!s5-TQ1Y!s5'!#;[,!s8%!#;[~!#;[h!$4mNQ3y!#;^$!~'$44!#;[~!#;[C23!#;[~!#;[e!}5&!#;MR44!#QK%!#;B~!#;BA41Q!#;7<!}I%3eQ42Q43O6O9Q1;Q!$jR&g01Jh!$^<%!#Gt$2I0!$i<%qQ1wf4f3f2f1O;O3ei2G1H!uw$Gi2H4bits!s4$Hi2I4hold!s4$Ii2J4fout!s4$Ji2K3fi!$GJ$Ki2L1m!s1$Lo").
Qed.
Lemma exit_grows : forall m fin fout hold bits x, m x <> None -> (EXM m fin fout hold bits) x <> None.
Proof. intros m fin fout hold bits x H. unfold exit_mem6. repeat apply wbytes_grows. exact H. Qed.
Lemma exit_msg : forall m fin fout hold bits v, cell s6u_segs m (ZP + 48) 8 v -> cell s6u_segs (EXM m fin fout hold bits) (ZP + 48) 8 v.
Proof. ltac2:(KReplay.run1z (kr_t_IfBkRun ()) [] "#$nLp%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005bS1:Q!s%-g01@1S1;g007OS1<f5g00CmS1=p,2ZPg00DjS1>!tY21:S1?Q!t\'@!s,%AO1S1BO1S1CO2S1Dg00LES1EQ!s%7g00LdO1!s$%S1F!s1,Gf0O5g01=JS1HQ1<g00I6S1IQ!s%-f6g00J>S1J!tt$!un$KHS1KQ1GQ!u1$I0g01BkS1Lf5g01CHf2Q1>!v2$S1MO2O2S1NO2S1OO2S1PO3S1QQ1J!sc%ZP!sR$!uG$RO2S1SO1Q!t'-P0f4O2S1TO2S1UO3S1V!sb0MO2S1W!sZ&Fg01CeS1XQ1=!s}$?!ve$!vZ$O1Q1Lg01E<g00<hp,1sp,1cp,1rO3S1YO1S1ZQ1NO2O2O1S1[O2S1\O3S1]!t{3!xu$^O2S1_!tG'Q!tB37!tB/FXQ!t/%`f4!t-'aO2S1bO3S1c!t-'1SQ!xm&B!wf%dO2S1e!v/'g00UdS1ff3g00SVS1g!sU'!y3&hQ1ff2!v2&i!w?%jO2S1kO3Q1DQ1Gf1!t72!s%%?Q!yo%!y-'lO2S1m!uP'iO2S1nQ!y8$Q1c!sp,eQ1k!s=']!s=,_Q1b!s='V!s=,WQ1\!s='Q!s=,SQ1U!s=%f6!s<'!w1&Pf0g00Q1S1oQ1hg00QYS1pp,1sO1O2S1qg00S:S1rg00COS1sQ1hO2S1tg00C3S1uQ1sQ!sW,Q1r!s7$gQ1h!s=-S1vO2!}l%!s+%S1wQ!sb&!su$xg00T3S1yg00TOS1z!sf/f1O3pB0000i202HapB0120S1{Q1xQ1y!so'!t1/!sF$|g00U3S1}!wT%!wy$~!sT%p,1SO2!s`'MO2S20!s4'f!sU+!u&221Q!vD$!zA'!s%/!y5%22!s,%3O1S24O1S25O2S26Q1t!t+&25!vC2!sH%7!t938!uR'!v$$25!uz,!ut&29!ut0!sh0!sF$:!t{'^O2S2;!tQ,1^!wn3!sH$<!tQ3=!tQ01^!tQ5>!tQ1<!tQ3?Q!yl'VDS2@!x|+2A!v/-@!yR8!sT/B!th3C!v;1@!y=3!tn'D!tn1B!tn3E!x>-7O1S2FO2S2G!tk-F!te3!sH$H!t_3I!t_1F!tY5J!tY1H!tY3K!tY,!yT%LO2S2M!tY-L!tY3!sH$N!tY3O!tY1L!tY5P!tY1N!tY3QQ1}!#8H,2R!|A'2ZPO2Q!|70!sL'!tT3S!xh+WbS2T!x:,U!uH-T!xh9!sT-V!s~3W!uT1T!xh;X!uZ1V!uZ3YQ1:g00YDS2Zg00YdS2[O1g00ZPS2\Q!s3&[NS2]Q1:f!t[$^g00\JS2_Q1:!sE$\hS2`g00]LS2a!s;'^7S2bg00^VS2cQ2cg00_6S2dg00_VS2eQ!sQ&Q2bQ!sG$Q!sB$`:S2f!tc%akS2gQ1:Q1sO2S2hg00jZS2ig00aHS2j!sA$3O2S2kO4g00c5S2lO7S2mg00cUS2nQ2cO1Q!t:9Q!t5$Q!s}$bNS2og00`eS2p!s<$kQ!tI&CO2O3S2qO4Q2lO7O8g00d7!sw,dO2S2rg00dYf0f2g00eKg00eeS2sg00fES2tO2g00feQ!s8$g?f0f2O2Q2tO3dg00gk!uZ%f1O3O4S2ui214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xa$4!sr$rQ1sf0O2S2v!zb'=f1!uC$S2w!xr04f0!z|$p,4HZP!sZ$xi257__arith!t1$5i267__sat65!s7$6i27!s7&6!s7$7i28!s7&7!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;!s7%70!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&!tx%@i2A!s7&!tx%Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7%8!tx%ES2yQ1qQ1wQ1{Q1|Q1~Q21Q26Q28Q29Q2:Q2;Q2=Q2>Q2?Q2AQ2CQ2DQ2EQ2GQ2IQ2JQ2KQ2MQ2OQ2PQ2QQ2RQ2SQ2UQ2WQ2XQ!}N$Q2Z!}7$Q!}?&Q2^Q!}'&Q2`!{:9!{Q@!{A2!#It/Q!#=I$!#=M$zO1S2{!{`%|Q!}$$kAS2}!sf$!sc%hO2S2~Q11Q24O1O3S30!|1&S31Q!}1I!t^%q!sy'MO2S32O3S33Q2oQ!t=&~Q18O3S34!}8+Q2rQ2u!wP$!y?%!y4%3!{g1=f0Q2{O2S35Q27O2S36!{r$=Q2w!t:&7!#9v2!{s11O2S3!y&%!{]&!s+$!{G&!s+$!{1&!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!ti&1Dg00DJS39Q1GO1S3:O2S3;!tv$eS3<!z4~!z4_m!x_Jh!xF$k!x8N!#4o&f1!wo1Q2x!sQ$!w_~!w_%g00NXS3=g00@PS3>Q1GQ3>!wu%!#>5$39f0O!yB$?!wn$i2F1n!u8$F!wu~!wu^!}VRkQ!}K%@Q2oQ!}=P!}$'f1!}#&A!}#4Q!|o~!|o6!wx&!|d$B!|d%g00hdS3CQ19Q1PO2S3Dg00iDS3EQ1GQ1OO2S3FO6Q3=Q!xm'g00P=S3GQ1uQ3;!#D?%S3H!s6$?Q1D!#D7$!xq~!xqJg014;S3I!#8{T!#7&%!}b'!sSB!y2$!#A[+7!y2FG!#5I&=f0!#@$$3J!y=&Kf0!#QJ%!sB$!s:$LQ3J!#H,%!#7N+O!t'%!yS~!yS&3GQ!xL&B!xL&eQ3DQ3FO6O=Q2yQ!#7A~!#7A~!#7A1!#>`1RO!~X$M!#7WU!~U&RO2S3N!#7b~!#7b=!}i/!z+'S!#7V,O!#4=%!#7Q~!#7Q~!#7Q23M!#7Q%P!#7Q[Q3N!}#$!#7O~!#7OF!wo$:O2S3Q!#7M$Q!#7H%UO2S3RQ!#7C%TO2S3S!#7C0!#3a%3;Q1SO2S3T!s4$O!#7<~!#7<QQ!#77\!}B+!sSBP!#77Y3K!#6s%!}o$U!#7,&Q3U!y,%!#7'~!#7'F!x;%Q!#7'+RQ3S!#7'~!#7'~!#7'83@!#6mV3A!#6c~!#6cEF!#6c,W!#6c,V!#6c~!#6c~!#6c:@!#SF,4O1S3WO2S3XO3S3Y!#6v]AQ3W!#6v~!#6vJWQ39Q1FO1S3ZO2S3[!#6~0\O2S3\Q3EQ1FQ1[O2S3]!#6~+F!#6~0!v8$^!s4$V!#6~~!#6~~!#6~1@!#6~HY!#6~\3L!#6t+L!y'%!#6t~!#6tF!x1%[!#6t+\Q3]!#Fy~!#Fy~!#FyH^!#Fy$_!#Fy\^O2S3`!#7<~!#7<Q_!#7<,a!#7<~!#7<~!#7<:_Q!#7%$b!#7%]`!#7%~!#7%M_Q!#6y$c!#6y0bO2S3d!#6y&aO2S3e!#6y;_O2S3f!s4$a!#6y~!#6y~!#6y1_!#6yHb!#Fyb!}o$g!#7'+g!#7'~!#7'L!x;%c!#7'+dQ3e!#7'~!#7'~!#7'HdO2S3hO3S3i!#7-\!sk$jO!#lV31Sp,3HS0O2S3k!sj$!#W7~!#W7;e!#7<,l!#7<~!#7<g!#gWH!#sg5?!#sm&z!$7c+O1O1S3mO2S3nO3Q2iQ!#sK,o!#8MOiQ32O3!#8JS!#s/&3mO2!#s+%p!~U'j!#XW8!yQ-!wz$q!sz$!#8j~!#8j/e!#Xe%r!#8j0kO2S3s!#Xe&jO2S3t!#Xe;eO2S3u!s4$l!#8j/p,5Hd_ZSg00O6!#jJ$2{p,1SQ3mO4S3v!#f5'!sC'O2!$8P$S3w!s?'!sT%2!#j4'xQ3GQ!t=&r!t=&S3yf0Q3w!{K~!{K$p-0!xU$!{Q4g00[!sA$!$-V$2O2f!s:$l!y~$O4S3z!{qa|Q2oQ!$,z%!$A+%2S3{!{E+|!{E+!#kd]!{b%{Q!#5z$}!t'&g014_!sc7f4O6S3~!|%Ei2G4__x!y+%Gi2H4__p!$,7$H!vq,1uQ35f1O2S40!yt'7Q1=f2!#6s$41O2f3!|L1!s+$G!s+$Hf0!{;,!|y$1D!ye%!yQ$fAO!$'Z$!|i~!|i%i2I2H!$5H$If0O1Q3x!zV~!zVAQ!z6c!y%+nO!#qx0S42!z1C3~!t'H}!#6j'!#BD,!yiC!ya%!yY61=f1Q3mO2f0O2S43Q3Gf3!y/&4!#y/$Q2w!$;`/!y^<D!#s3$44Q1e!ya~!ya=!y[,n2001000010211000!s'$i2J4Hse!$7/$JQ3yeQ3sQ3t!#CM~!#CM~!#CMHlO2S45O3S46!#CM\!sk$7!#NX2!#C?~!#C?5!#SU-m!#C?+48!#SU~!#SUh!#B-O46Q3X!#B-U!#At'47!#SR:!#Af~!#Af5m!#SR$49!#Af0nO2S4:!#SR&iO2S4;!#SR;mO2S4<Q1uQ48!#Af7Q!#AP$3wQ!#@|$!sS&9!#@|&4=!#@|~!#@|D!#9LE!#?wp!~L%>!#T_&!#?ZF!#8o8!#?@4!~f$?!#?@Jm!zE%!#?@~!#?@=!#?:~!#?:o!#>Zj4>!#3>'!#>Zc!#>I1?!#3W%!#>IE44!}j$!#>>~!#>>Y!sL$JQ4=eQ4:Q4;O6O=Q1;Q1<g01Jhf!#N3$!u/&I0p,2P0Q1ZQ1`f5f4f3f2O;!$bW&O5ei2K1H!tB$Ki2L1v!s1$Li2M4bits!s4$Mi2N4hold!s4$Ni2O4fout!s4$Oi2P3fi!$?S$Pi2Q1m!s1$Qo").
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
  pose proof (MEMI_ob_b _ m0 (f_ob f) HM0) as Mbytes. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B.IfwCtx.MEMI_scalars C _ m0 (f_ob f) HM0) as Msc.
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
