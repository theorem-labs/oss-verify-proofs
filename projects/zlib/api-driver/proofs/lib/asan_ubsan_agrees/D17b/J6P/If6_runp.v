(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_run carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p If6_2p If6_3p If6_4p If6_5Ip If6_6p If6_7p If6_8p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_runp () := KReplay.lz_vm "##yLC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arr!tD<4prod!td/!vd4Z00C9!t`Z3J6S:InffastCtx6MEMINV!uW\4D17b2DP5DPImg5psegs!vLs7arr_len!s~l<InflateState9ic_outbuf!u{a3J6P6If6_1p7SAVED6p!wklffx_of!suk:MEMI_saved!sy\2E16SymAux6fcells!{5<3nat00C46Stdlib5Lists4List2InC;!w9c8If6_runp3FXG:!w?%P_in!t^25Logic3and00C5!tZ&6ZArith6BinInt1Z2le!#4j=Z01!s`<3add!sC<6of_nat!t%@2C<!v$p4Walk4xmemK!#54B1K!#48@1!y;f@!y;%_store_farC8!szZ7CatExec6wbytes!tj_:SymEx2Expr2zw!#;$:?!s<26BvBase=Z_to_le_!tU$K!{d@2!sEA1!#4#d9InflCtx6p:msg6p_addrC!{i78eq_ind_r!xDf3sep!yS=list01I!~W'9micromega:ZM!s1';!|9%!tM$!#<w=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'!#5b+!su35eKind!u|=uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI22!sIE1!tbD3Op203K!vaA1!#5jC2!wj<8B!ul&!sH6!{?-CZ!sT$Checker_soundK!}F72eq01!xa=bool00K!sFA1I!t$;0!ttA=!tt0C!{k<4f!zV5!t3&or00C!vm<length!#8;cD!sn%_!#6r/!#<^;>pow_pos_nonneg!#Dex:is_lenbit!tW=2lt!#>p<pow!vp84True!#@3=:pow!uP~te7is_!uM$!t+x;is_distbit!#Db<:comparison!v$>7!sL%e!~sI5!#3eD7!#;Z_MemRel5cells!sofA!#Ah$write_other!u7E5!z,=mul!tcf9!s7$_out!#KSj5FFall!#?+A2!u1f@!u1+_!#Did!sz&;sub_frang!suhA!su-_later!ung!s{/here!~6y8ic_inpu!#5H=sub!sC=div!#V6r6wrap32!s}l;!uf&Fast6x_last!t&x5x_en!#P]=modulo!#WTi6p:exit_mem6pI!y1x=i!s3%_state!#]Ra8ISLayout;isl_scalars!#VE`2DP2Zi4IS6P:is6_LENFIX!szl;is6_DISTFIXK!uqh7is_ptrs!#TI]!sv0<isl_upd!#>5}9iset_hold!u%r!sy`!#5|+Bfield!#<]/!twi:isl_l!s1$!swi8isl_va!#?J]!su5SIZE!suiA!ue,_within!yf~!zn%!xke4ce!#?i3!#ag,1!#<tfcell!yt0!t=+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI!#^KI<MemImageType7Segment!#Ow-!tp5@r!uS,rop!v$AI!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'38symmetr!sQF<eq_S!sT%ic!#MK<add_0_!#E0f?!{:-same!#V>59SatDivModCZ_div!#Qo%!s,&".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ff_loop (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80)
    (fun f => match fast_trip (ffx_of s c r) s f with
              | FCont f' => if (f_in f' <? x_last (ffx_of s c r)) && (f_out f' <? x_end (ffx_of s c r)) then inl f'
                            else inr (f', None)
              | FBreak f' mode msg => inr (f', Some (mode, msg))
              end)
    (fun f => (f, None)) (ff0_of s c).

Definition ff_fin (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).

Definition ff_post (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.

Lemma inflate_fast_eq : forall s c r,
  inflate_fast (mkW s c r) = let '(f, mm) := ff_loop s c r in ff_post s c r (ffx_of s c r) (ff_fin f) mm.
Proof. intros. reflexivity. Qed.

Lemma ff_fin_eq : forall f, 0 <= f_bits f < 64 ->
  ff_fin f = mkF (f_in f - f_bits f / 8) (f_out f) (f_hold f mod 2 ^ (f_bits f mod 8)) (f_bits f mod 8)
                 (f_len f) (f_dist f) (f_op f) (f_from f) (f_ob f).
Proof.
  intros f Hb. unfold ff_fin. cbn [f_in f_bits f_hold f_out f_len f_dist f_op f_from f_ob fset_in fset_bits fset_hold].
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_mod (f_bits f) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (f_bits f) 8 ltac:(lia)).
  rewrite (wrap32_id (f_bits f - f_bits f / 8 * 8)) by lia.
  replace (f_bits f - f_bits f / 8 * 8) with (f_bits f mod 8) by lia.
  rewrite land_zmask by lia. destruct f; reflexivity.
Qed.

Lemma SAVED6P_in : forall regs0 x e, In e (SAVED6p regs0 x) -> let '(o, w, _) := e in 0 <= o /\ o + Z.of_nat w <= 112.
Proof.
  intros regs0 x e He. unfold SAVED6p in He. cbv beta zeta in He.
  repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He.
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
(*     (         ): sep_solve's goals here are region disjointness (P/S, P/Z,    , sp/S, sp/Z) or arithmetic inside one
   region (      p8); each follows from ONE Section sep fact. sep_solve tries a full-context lia and then each sep fact
   over the full context (0.7-2.5 s u per goal); sep_fast tries each fact in a context cleared to it first, then
   sep_solve unchanged *)
Local Ltac sep_fast :=
  first [ solve [ clear - Hd_PS; unfold sep in *; lia ] | solve [ clear - Hd_PZ; unfold sep in *; lia ]
        | solve [ clear - Hd_ZS; unfold sep in *; lia ] | solve [ clear - Hd_spS; unfold sep in *; lia ]
        | solve [ clear - Hd_spZ; unfold sep in *; lia ] | solve [ clear - Hd_spP; unfold sep in *; lia ]
        | solve [ clear - Hd_PI; unfold sep in *; lia ] | solve [ clear - Hd_PW; unfold sep in *; lia ]
        | solve [ clear - Hd_ZI; unfold sep in *; lia ] | solve [ clear - Hd_ZW; unfold sep in *; lia ]
        | solve [ clear - Hd_SI; unfold sep in *; lia ] | solve [ clear - Hd_SW; unfold sep in *; lia ]
        | solve [ clear - Hd_spI; unfold sep in *; lia ] | solve [ clear - Hd_spW; unfold sep in *; lia ]
        | sep_solve ].



(* [comment removed for export] *)
Hypothesis WLEG1 : wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x2fc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x314)) : word).
Hypothesis WLEGW1 : wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3bc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word).
Hypothesis WLEG3 : wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) ((waddr! (AddrP.f_inflate_fast + 0x410)) : word).
Hypothesis WLEG2 : wleg2_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Hypothesis W3 : w3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Hypothesis W3C : w3c00_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Hypothesis DO3 : do3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Local Notation FB := (FB (s:=s) (c:=c) (r:=r)).
Local Notation CINV := (CINV (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB)).
Local Notation BINV := (BINV (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0)).
Local Notation SIMRES := (SIMRES (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB)).
Local Notation SIMRES_steps := (SIMRES_steps (mem:=mem) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB)).
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition xmem (m0 : word -> option byte) (mm : option (Z * option Z)) : word -> option byte :=
  match mm with None => m0 | Some (md, mg) => brk_mem m0 ZP S md mg end.

(* [comment removed for export] *)
Definition XINV (regs0 R : bvmap 5 word) (m' : word -> option byte) (f' : ffs) (mm : option (Z * option Z)) : Prop :=
  getr R 2 = zw sp /\ getr R 10 = zw ZP /\ getr R 12 = zw S /\ getr R 15 = zw (I0 + x_last X) /\ getr R 16 = zw (P0 + x_end X) /\
  getr R 13 = zw (I0 + f_in f') /\ getr R 14 = zw (P0 + f_out f') /\ getr R 11 = zw (f_hold f') /\ getr R 17 = zw (f_bits f') /\
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\
  FB f' /\
  exists m0, MEMI (SAVED6p regs0 X) m0 (f_ob f') /\ m' = xmem m0 mm.

Lemma CINV_XINV : forall regs0 R m' f', CINV regs0 R m' f' -> XINV regs0 R m' f' None.
Proof.
  intros regs0 R m' f' (HK & HM & Hg3 & Hg4 & H13 & H14 & H11 & H17 & HFB).
  destruct HK as (K2 & K10 & K12 & K15 & K16 & _).
  unfold XINV. repeat (split; [assumption|]). exists m'. split; [exact HM | reflexivity].
Qed.
Lemma BINV_XINV : forall regs0 R m' f' md mg, BINV regs0 R m' f' md mg -> XINV regs0 R m' f' (Some (md, mg)).
Proof. intros regs0 R m' f' md mg H. unfold If6_7p.BINV in H. unfold XINV. cbn [xmem]. exact H. Qed.

(* [comment removed for export] *)
Definition LRES (regs0 regs : bvmap 5 word) (m : word -> option byte) (res : ffs * option (Z * option Z)) : Prop :=
  exit_ok (fst res) = true /\
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) m' s6p_rom) /\ XINV regs0 R m' (fst res) (snd res).

Let mstep : ffs -> ffs + (ffs * option (Z * option Z)) :=
  fun f => match fast_trip X s f with
           | FCont f' => if (f_in f' <? x_last X) && (f_out f' <? x_end X) then inl f' else inr (f', None)
           | FBreak f' mode msg => inr (f', Some (mode, msg))
           end.
Let okstep : ffs -> ffs + bool :=
  fun f => if trip_ok X s IN ON WN f then
             match fast_trip X s f with
             | FCont f' => if (f_in f' <? x_last X) && (f_out f' <? x_end X) then inl f' else inr (exit_ok f')
             | FBreak f' _ _ => inr (exit_ok f')
             end
           else inr false.

Lemma loop_sim : forall n regs0 regs m f,
  CINV regs0 regs m f ->
  match iterK_nat n okstep f with inl _ => false | inr b => b end = true ->
  LRES regs0 regs m (match iterK_nat n mstep f with inl f' => (f', None) | inr r => r end).
Proof.
  induction n as [|n IH]; intros regs0 regs m f HC Hok; cbn [iterK_nat] in Hok |- *; [discriminate Hok|].
  unfold okstep in Hok. unfold mstep. fold mstep. fold okstep in Hok.
  destruct (trip_ok X s IN ON WN f) eqn:Ht; [|discriminate Hok].
  pose proof (trip_sim C WLEG1 WLEGW1 WLEG3 WLEG2 W3 W3C DO3 regs0 regs m f HC Ht) as HT.
  destruct (fast_trip X s f) as [f'|f' md mg].
  - cbn [If6_7p.SIMRES] in HT. destruct HT as (R1 & m1 & Hms1 & HC1).
    pose proof HC1 as HCc. destruct HCc as (HK1 & HM1 & Hg3 & Hg4 & A13 & A14 & A11 & A17 & Bh & Bb & Bi & Bo).
    destruct (blk_LATCH C m1 (f_in f') (f_out f') R1 HK1 A13 A14 Bi ltac:(lia)) as (R2 & Hms2 & HK2 & Hfr2).
    assert (HC2 : CINV regs0 R2 m1 f').
    { unfold If6_7p.CINV. split; [exact HK2|]. split; [exact HM1|].
      split; [rewrite Hfr2; exact Hg3|]. split; [rewrite Hfr2; exact Hg4|].
      split; [rewrite Hfr2; exact A13|]. split; [rewrite Hfr2; exact A14|].
      split; [rewrite Hfr2; exact A11|]. split; [rewrite Hfr2; exact A17|].
      unfold If6_7p.FB. lia. }
    destruct ((f_in f' <? x_last X) && (f_out f' <? x_end X)).
    + specialize (IH regs0 R2 m1 f' HC2 Hok). revert IH.
      destruct (iterK_nat n mstep f') as [f''|[f'' mm]]; intros [Hx (R3 & m3 & Hms3 & HX3)];
        (split; [exact Hx|]); exists R3, m3; (split; [|exact HX3]);
        (eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]).
    + split; [exact Hok|]. exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply CINV_XINV. exact HC2.
  - cbn [If6_7p.SIMRES] in HT. destruct HT as (R1 & m1 & Hms1 & HB1).
    split; [exact Hok|]. exists R1, m1. split; [exact Hms1|]. apply BINV_XINV. exact HB1.
Qed.

Lemma ff_loop_sim : forall regs0 regs m,
  CINV regs0 regs m (ff0_of s c) -> ff_ok s c r = true -> LRES regs0 regs m (ff_loop s c r).
Proof.
  intros regs0 regs m HC Hok. unfold ff_loop. rewrite iterZ_nat.
  unfold ff_ok, loop_ok in Hok. rewrite iterZ_nat in Hok.
  exact (loop_sim _ regs0 regs m (ff0_of s c) HC Hok).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma xmem_saved : forall regs0 m0 ob mm, MEMI (SAVED6p regs0 X) m0 ob -> fcells DPImg.psegs sp (xmem m0 mm) (SAVED6p regs0 X).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#$$Sp%1p%2p%3p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1O1g002iS14Q10Q12!s%4!sL$S15O1S16!s2%7O1S18O1S19O1S1:O2Q1:g003LS1;Q!sp&!sR&<O1pB1!t[%3nQ1;g005BS1=g005bS1>Q1;Q1>O1O2S1?!t\$6@g007OS1@p,3memp,2spg008\Q1>g00:4p,1cO1O2p,2ZPp,1Sp,2P0g00;TS1Af3g00<ep,1sp,1cp,1rO3S1BO2f2f1O:g00>4Q!t+0!sN%!ss/Q1Af4Q1BO2S1Cf3f2f0O;g00?GS1D!sc$2spf3Q1CO4Q1=!s%$>g00@QS1EO2S1FQ1>O2S1Gg00A0Q1Gf!sz$6!sz&HO3S1Ig00AGf7Q1Bf1f0O4i202HepB0120i211!s1%1Q1GQ1I!t2$FQ1>p-0f1!t@%Q1E!s4$g00Bag00C<S1Jg00CXS1Kf!vs$LQ!s8$D6S1M!sO$DSS1Nf0O1O2g00E3S1O!xa11!s%$!xg&P!y<%O1S1QO1S1RO2O2i221pi231oi241wn2001122000120123124i251z!s?&1!s?'2125pB1120!s+$1!xk$?Q!vp,g00EQS1Sf6f0O2Q1A!v;$O2O4f3!sP$!uk%!yI%!s^-Q1Sf8g00FjS1TQ1?f0O2!sf%9!sf'0!s`0;!s4$!sf0<Q!sa$g00GLS1U!sU-!xl$4!sx'=!sx/g00GlS1V!so,Rg00I@f=g00JHQ1M!yn$Q!w&6!w#&W!w#,XO2S1Y!{k$KRS1Zg00LOS1[Q!s%7g00Ln!sb,\!s1,]g00MMS1^!xS%S1_O3Q1Af>!z:&`!td$1S!tc$6O1S1aO2S1bQ1ZQ1\f3O2S1cQ!uJ0f=Q1`Q1YQ1_f9g00NdS1dQ1EQ1]Q1Eg00OBS1e!sT'!sO$!yy%4i261n!{,$6!vp$>g00PIS1fg00PiS1g!ue$QUS1hQ!s3&R5!sM%RSS1iQ1>f2O2!zx$S1!#31$4S1jg00SOS1k!s8$g00SmS1lg00TQS1m!s;'U<S1ng00U[S1oQ1og00V;S1pg00V[S1qQ!sQ&Q1nQ!sG$Q!sB$W?S1r!sB;cS1s!tn%XNS1t!s1%Y1S1u!uV$!v\$vg00YTS1w!s9$RO2S1xO3S1yg00Z7S1zQ!sT&!#6_%2S1{O4g00Z^S1|O7S1}Q!tP9Q!tK$Q!tF$Q1{Q1xO3Q1zQ1vO4Q1|O7O7g00[>S1~Q1oO1Q!u[9!t+By!sy$!t2+!u=%XO2S20O3S21!t:&!trG21!sf'aO2S22!t}4O8g00[`!so,pO2S23g00\Bf0f2g00]4S24g00]NS25g00]nS26O2g00^NQ!s8$^hf0f2O2Q26O3dg00_T!tB$Kf1O3O4S27i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!zx$:i2;4__x2!s4$;!{-+`3S28Q1JQ1Mf0!xV%29f1O2S2:!s=&1!s=&;!#4@%!sV%2;Q1Mf2!vr&<O2!sT%Q2<!vE$f1O2O2!#;~$pB112:!s+$;f0!#:C%2spp,6Hd_spZO3i2<7__arith!u3$<Q!}A3Q1]O1S2=O4eg00`MS2>Q1<Q1_O2S2?g00`mS2@!~'$!#3;&2AO6g00bCS2B!#4l&!#4`$2Cg00bkS2Dp,1s!sS%Eg00dLS2FQ1KQ2CO2S2G!uJ$KQ!sM,Q!sE$g00dhS2HQ2C!sB-S2I!uh'S2J!s/'K!sj'!sx$Lg00eES2Mg00eaS2N!si/f1O3pB0000i2=2Ha!wq$=S2OQ2LQ2M!so'I!vv0=S2PQ2BQ2C!uY$1!s%'P!u_%QO1S2RO1S2SO2S2TQ!uK,S!uE'Q!u@&!sH$U!u:,V!s/'W!tO&!t}&S!tw,!tq'X!tq1U!tq3Y!tq-7O1S2ZO2S2[!t\-Z!t\3!sH$\!t\,]!s/'^!t\1Z!t\5_!t\1\!t\3`!t\%g00fES2a!x/,b!t_-a!xb1!te'!sT-c!tk,d!s/'e!tk1a!xH3!tq'f!tq1c!tq3g!vO-8O1S2hO2S2i!tn-h!th3!sH$j!tb,k!s/'l!tb1h!t\5m!t\1j!t\3n!t\,!yh%oO2S2p!t\-o!t\3!sH$q!t\,r!s/'s!t\1o!t\5t!t\1q!t\3u!x,+gcS2v!wW,w!t_-v!x,9!sT-x!tk,y!s/'z!tk1v!x,;{!tq1x!tq3|f1Q24g00iEg00ik!sL$C!#6=$GeS2}O1S2~Q2yf4Q!s3$30Q2rf7!s3&1Q2kf:!s3&2Q2df=!s3&3Q2]f@!s3&4Q2VfC!s3&5Q2JQ1>Q1fQ1gO1Q!#?s%Q!#?f$1O2S36Q!#?S%Q1l!#<AU!#;J$O!#My6!s%51!s+'1Q!#DN+!s$=S37O2!#<E/Q!#>='!tcFKO2S38!#=,08Q23Q27!#;t$!#;h$!#;_$!#;W$!s^$JQ37!#Hu$L!x/-:f0!#:?%4Hsp0O2!#:2$i2>7__sat7!so%>i2?!s7&6!s7$?i2@!s7&4!s7$@i2A!s7&!sj%Ai2B!s7&0!s7$Bi2C!s7%6!s{%Ci2D!s7&!s{%Di2E!s7&5!s7$E!s='F!s=&!uS%F!se'G!s=&9!s7$G!t5'H!tF&1!s7$H!t]'I!s=&3!s7$I!u,'J!s=&!tA%J!s+$?i2K!s=&!tA%K!s+$!ve$1K!vP$O2eS39Q2EQ2KQ2OQ2PQ2TQ2WQ2XQ2YQ2[Q2^Q2_Q2`Q2bQ2eQ2fQ2gQ2iQ2lQ2mQ2nQ2pQ2sQ2tQ2uQ2wQ2zQ2{Q2|Q!|=$Q!|6$Q!|/$Q!|$$Q!{y$Q!{r$Q!{k<!{acyg00jLS3:g00k3S3;!z:,2CO2S3<Q10Q2RO1O3S3=!zA&S3>!{+JyQ1zQ!s|%3<Q19O3S3?!{/N2FQ29Q2UO2S3@Q!#B}$!#7m1!{;11!{;'!x1%!xN%!xk%!y0%!s+$B!s+$C!s+$D!s+$E!s2-F!sD-G!sV-H!sh-I!sz-!y\&!s+$!yQ/M!#Cp&O2!u'$eS3A!yY~!yY~!yY>38Q3:!#4L+S3B!y1I!#5+%!#L7$vQ20O3S3C!y1Q1Kf0O2S3D!#:N%!#IK$XO2S3E!y:6ZPp,4HZP0!y:~!y:SKQ1YO2eQ!#Ta,!yR%!#TW,!yT%!#TW%!yV~!yV{!#34K!x{$3CQ!#QA&!#31O!~~%1MQ3EQ1a!vS+!xr:!#3-~!#3-SQ1YQ2=!#3+&Q2?Q2AO6f8O>!y-'\!s+$!#PI,b!#Zd'!y-%S3F!va$!#A^5j!~>D!#W-9!#X7K!#Aw41!s/'Q!#AE2GO2S3H!#Vi3Q!#Xcm22O3S3I!#XXM3I!u;-5O1S3JO2S3K!#X`5!zGA!#W+-Q28Q!#Vk,3GO2!#Vh8aO2S3L!#Vh'3LQ3J!#Vh@1S!#Vg/SO!#@t$<!y94Q1\O1S3MO4eS3NQ!#VZ%cO2S3OQ2@!#b2&3PO6Q39Q!#:>~!#:>|!#9iZ!y=$Q!#3iN!#9_0!w~$R!#3k41Sp,3HS!#9]~!#9]UbO2eS3S!#3X0!#4+$b!#9`6S3T!#Fn~!#Fn~!#Fn<!xj'3HO3Q3:Q!#FQ'!#:@OQQ!~y'!#FKR1Mf0!~h$Q2U!~O,R!~O$!#:O7!yb&!#:M~!#:MUbQ3M!#FS+UQ3OQ3P!#:P&!#qp/=!#qp$Q!#qk03!s<$>f0O2!#qs&`O4ei2L1!#aT$Lf0O1!#oN1;Q1Af<!#p7$3VQ!#o{'1O2S3Wf7!{@,3FQ!#5C'3WO2S3X!#5C%!sR$Y!#5C'!{u/3TQ3UQ3XQ3YO6f6!u@4;!u@81!yO$>O1!u>&3VO4en1011230002111250!#hz$3i2M2md!s2$Mf1f0O2!#wE/1125123!sF$2f0!t+%!tR05!t<$?!}`$1H!t85200i2N3Hin!wv$Ni2O2HS!s2$Oi2P2HM!t'$Pi2Q2mm!s2$Qi2R2ob!s2$Ri2S2m!#[S$Si2T5regs!s5%To").
Qed.

Lemma xmem_mapped : forall regs0 m0 ob mm, MEMI (SAVED6p regs0 X) m0 ob ->
  mapped (xmem m0 mm) sp 112 /\ mapped (xmem m0 mm) ZP 112 /\ mapped (xmem m0 mm) S 7176.
Proof.
  intros regs0 m0 ob mm HM. pose proof (MEMI_FINV _ m0 ob HM) as HF.
  pose proof (FINV_map_sp _ m0 HF) as M1. pose proof (FINV_map_Z _ m0 HF) as M2. pose proof (FINV_map_S _ m0 HF) as M3.
  destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; [| | split; [exact M1 | split; [exact M2 | exact M3]]];
    (split; [|split]); repeat apply mapped_wbytes; assumption.
Qed.

Theorem inflate_fast_run : forall regs,
  getr regs 1 = ra -> getr regs 2 = zw (sp + 112) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> 0 <= ir_out r < 2 ^ 32 ->
  ff_ok s c r = true ->
  let '(f, mm) := ff_loop s c r in
  exists R m0,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_inflate_fast) : word) mem s6p_rom)
                   (mkst R ra (exit_mem6p (xmem m0 mm) ZP S I0 P0 (x_last X) (x_end X) (f_in f) (f_out f) (f_hold f) (f_bits f)) s6p_rom)
    /\ getr R 2 = zw (sp + 112)
    /\ (forall k : reg, In k [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R k = getr regs k)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ MEMI (SAVED6p regs X) m0 (f_ob f) /\ FB f /\ f_bits f / 8 <= f_in f.
Proof.
  intros regs H1 H2 H10 H11 Hir Hok.
  destruct (prologue_step C regs H10 H11 H2 Hir) as (R1 & m1 & Hms1 & HK1 & (A13 & A14 & A11 & A17) & HM1 & Ag3 & Ag4).
  assert (HC1 : CINV regs R1 m1 (ff0_of s c)).
  { unfold If6_7p.CINV, ff0_of, If6_7p.FB. cbn [f_in f_out f_hold f_bits f_ob].
    split; [exact HK1|]. split; [exact HM1|]. split; [exact Ag3|]. split; [exact Ag4|].
    split; [exact A13|]. split; [exact A14|]. split; [exact A11|]. split; [exact A17 | lia]. }
  destruct (ff_loop_sim regs R1 m1 HC1 Hok) as [Hx (R2 & m2 & Hms2 & HX)].
  destruct (ff_loop s c r) as [f mm]. cbn [fst snd] in Hx, HX.
  unfold exit_ok in Hx. apply Z.leb_le in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  destruct HX as (B2 & B10 & B12 & B15 & B16 & B13 & B14 & B11 & B17 & Bg3 & Bg4 & HFB & (m0 & HM0 & ->)).
  pose proof HFB as (Bh & Bb & Bi & Bo).
  assert (Hh64 : f_hold f < 2 ^ 64) by (pose proof (Z.pow_le_mono_r 2 (f_bits f) 64 ltac:(lia) ltac:(lia)); lia).
  destruct (xmem_mapped regs m0 (f_ob f) mm HM0) as (Wsp & WZ & WS).
  unfold mapped in Wsp, WZ, WS.
  destruct (blk_EXIT C regs R2 (xmem m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)
              B2 B10 B12 B15 B16 (xmem_saved regs m0 (f_ob f) mm HM0) Wsp WZ WS H1 B13 B14 B11 B17 Bb ltac:(lia) Bi Hx ltac:(lia))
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
  apply cell_write_other; rewrite ?length_Z_to_le_bytes; [ | lia | cbn; lia | lia | cbn; lia | cbn; sep_fast ].
Local Ltac cso :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; [ | cbn; lia | lia | lia | lia | cbn; lia | cbn; sep_fast ].
Local Ltac fwo :=
  apply (fields_write_other DPImg.psegs _ S isl_layout _ isl_SIZE); rewrite ?length_Z_to_le_bytes;
  [ | exact isl_layout_within | lia | unfold isl_SIZE; lia | lia | cbn; lia | unfold isl_SIZE; cbn; sep_fast ].
Local Ltac sfr := first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; sfr ].
Local Ltac awb := apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; [ | lia | cbn; lia | cbn; sfr ].

(* [comment removed for export] *)
Lemma xmem_out : forall m0 mm g, cells DPImg.psegs m0 P0 1 1 ON g -> cells DPImg.psegs (xmem m0 mm) P0 1 1 ON g.
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#$'+p%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000Q19g005BS1;g005bS1<Q19Q1<O1O2S1=O1Q1<Q1<!sT%g00kVS1>g007OS1?f2p,2P0g00E3S1@Q13!t@$LOS1Ag00LnS1B!s8$8\Q1<g00:4p,1c!t&%Cf0O7!t;$=Q1>Q1?g00EQS1Df4f0O!t$%Q!s{&Q1AQ1BO1Q1Cf2O7f2!s[$;Q!t|,!si%Q1Df6g00FjS1EQ1=f0O2!sq>4O7f0!sk09!s4$!sq':Q!sl$g00GLS1F!sP-f2f0O4!t'@8!t'&g00l_S1G!uX%I@f;g00JHg00D6S1Hp,2ZP!sf$!xK01:S1I!sz$!s$,S1JO2S1K!vq$KRS1L!t>$!s%8B!s[,M!s1,Ng00MMS1Of0!wK%PO3!u7<9Q1Hp,1S!sB$5O1S1QO2S1RQ1LQ1Mf3O2S1SQ!uO$f;!sl?KQ1Pf8g00bCS1T!ub'!zy&Ug00bkS1Vp,1s!tc%Wg00dLS1Xg00CXS1YQ1UO2S1Zg00C<S1[Q1YQ!sW,Q1XQ1Yg00dhS1\Q1U!sB-S1]O2!z{%S1^!s/'_Q!sj&!s}$`g00eES1ag00eaS1b!si/f1O3pB0000i202HapB0120S1cQ1`Q1a!so'!t4+pB1!sF$dQ1T!sn$@Q1I!s%1!uo&e!s,%fO1S1gO1S1hO2S1iQ1Z!s{'h!uR'Q!uM&!sH$j!uG,k!s/'l!t\'!u2%h!u+,!t~'m!t~1j!t~3n!t~-6O1S1oO2S1p!t\-o!t\3!sH$q!t\,r!s/'s!t\1o!t\5t!t\1q!t\3u!t\%g00fES1v!x<,w!t_-v!xo1!te'!sT-x!tk,y!s/'z!tk1v!xU3!tq'{!tq1x!tq3|!vO-7O1S1}O2S1~!tn-}!th3}O2S20!tb+2!#7&%S22!tb1}!t\423!t\0!sk,!t\&24!t\-fO1S25O2S26!t\,25!t\2!sH%7!t\,8!s/'9!t\025!t\5:!t\17!t\3;!x,+gcS2<!wW+2=!t_-<!x,8!sT/>!tk,?!s/'@!tk1<!x,:2A!tq1>!tq3Bf1g00]4S2Cg00iEg00ikQ!~r&O2Q1ZeS2DO1S2EQ2?f4Q!s3%FQ28f7!s3&GQ21f:!s3&HQ1yf=!s3&IQ1rf@!s3&JQ1kfC!s3&KQ1^g00PIS2Lg00PiS2MO1g00QUS2NQ!s3&S1S2OQ1<!s3%OS2P!s3'W?S2Qg00TQS2R!s;'U<S2Sg00U[S2TQ2Tg00V;S2Ug00WcS2V!#9|$YTS2WQ1<!#7L&O2S2Xg00Z7S2YQ2XO4g00Z^S2ZO7g00[`Q!t0&Q2UO2S2[g00\Bf0f2Q!vS$]NS2\g00]nS2]O2g00^NQ!s8$^hf0f2O2Q2]O3dg00_T!tF$Yf1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!x5$!#9R&!u4'f0i247__arith!sN$4i257__sat78!s7$5i26!s7&6!s7$6i27!s7&4!s7$7i28!s7&2!s7$8i29!s7&0!s7$9i2:!s7%6!s{%:i2;!s7&!s{%;i2<!s7&5!s7$<!s='=!s=&7!s7$=!se'>!s=&9!s7$>!t5'?!tF&1!s7$?!t]'@!s=&3!s7$@!u,'A!s=&!tA%A!s+$6i2B!s=&!tA%B!s+$5Q1[g00DSS2_!#>\+!vh,eS2`Q1WQ1_Q1cQ1dQ1iQ1lQ1mQ1nQ1pQ1sQ1tQ1uQ1wQ1zQ1{Q1|Q1~Q22Q23Q24Q26Q29Q2:Q2;Q2=Q2@Q2AQ2BQ!|K$Q!|D$Q!|=$Q!|6$Q!|/$Q!|$$Q!{y$Q1<Q2L!{e$Q!{m,RSS2aQ1<f!zj$bQ!{m,SmS2c!z^,SQ!{^$Q2UQ2Q!s=9V!t1$!{f%YO2S2dg00jLS2eg00Y1S2f!sA$3O2S2gO4Q2ZO7S2hg00[>S2iQ2TO1!t'BdQ2YQ!sc+O8Q2[Q2^!wH$!xA%!yx%3i2C4__x1pB012C!tE$XQ1Yf0O2S2j!#4a$f1!#4`/Cf0p,2P0p,3HP0O!so%!{$%!xn%!zH%!xc%!ze%!ys%:!s+$;!s+$<!s2-=!sD->!sV-?!sh-@!sz-!yv&!s+$!yk&S2k!yK~!yKJ!yN95S2l!sA$!yT$2O2S2mf1Q!#6R%O4!y`'Q!y[Vg00XNS2n!t-$gQ!yN&2!#6Q'oO3S2pQ!yn$k3S2q!z7-UO2S2rQ11Q1gO1O3S2s!yD&Q!yyI!tD&g00n4!s1$XQ2oO3O3S2t!z<$!t<%rQ18O3S2u!zJD!zB%i2D4__x2!s4$D!vv&1XQ1Hf0!}3%vQ1jO2!zZ$Hf1g00nWS2w!#3I&f2O!w'$x!#@%2C!s+$Df0Q1C!{#,1O!#4z$!{#~!{#Iy!#5L~!#5LWQ!#5=+!z[<hQ!#4>N!zg+!zA%JO2S2zO3S2{!y3J!sf$!#4E%!xl$!sk&|!#4P5ZPp,4HZ!#4Q~!#4QNg00NdS2}g00@QS2~Q1NQ2~!{+%Q1KQ2_!#Rg%30!zx$i2E1n!ul$E!y0~!y0}!#3BFQ!#D3+!#\@-e!#U|'3!s'$2O2S33O3Q2eQ!#4TX{!t8'QO2S34O3!zM$u!z4N!#40%Q32O2!#4-,Q2|!s{$!#3s3!zA01!zA~!zAN!z'/Q1N!z+%5!u1$eg00`MS36Q1:Q1PO2S37g00`mS38Q1NQ!#ZE'39O6Q2}Q!{#'g00`3S3:!t&%!#Yq$!#73+Q1CO!x+$;Q1KO2S3<Q1[Q3!#?#$O2O2!{G'!#84$!z#6!#<&$mf1!#</%3O2O4S3=!z>Bg00V[S3>!zZVp!y2$!#<9$!#Xq%2S3?!#Bf&3@!z0G3?Q!zp%!#Bd-!zr,!tgXt!#6B+3?Q2zO3S3A!{t+!tbFAQ!{a+!tb,!{cC!#<v$i2F4__x!s:%F!wv,!xg%2vf!xT$B!#='%2!|5$!#cx$!sI'xQ1Hf3!#7V$3C!|N+3C!|N$f1!x|%!#=D2!s+$F!|[&!#=O+5Hd_PZO!|^%4Q3:Q!yp&5!yp+S3DeQ!s&$7Q39O6O@Q2`Q2kQ!#<X~!#<X~!#<XW34O3S3E!#<M\QO2S3F!#5241Sp,3HS!#Iv~!#IvN3G!#4C&M!#<D,R!#<D,H!#7I%012ES3I!#<B~!#<B~!#<BWI!s/&3!#l0,!#<N$!}D$K!#<I]3E!t?-4O1S3LO2S3M!#<Q^J!#<Q03FQ3L!#<Q9!zE&!#<O~!#<OURQ2_Q1M!z7%N!#<O$S3OQ!#<M%SO2S3PQ38!#nz&3Q!#<C+!z~$!#62$3;Q1RO2S3R!s4$H!#;|1S3SQ!#<#;!#;hC!#9z:!#:~LK!#:~~!#4h%T!#:~NTQ!z6+!#:~R!#:v5!#:l-J!#:l:QO2S3U!zi,U!zi$!#:lD1S!#:k1S!#:k/!x_%N!#:k,VeQ3VeS3WQ3PQ3QO6O@!#xk+;!#xk$Q!#xf03!s<$<!u/$!#xn@9O7ei2G1!#sY$Gf0O1!#vK%9!sZ<7Q!#v}'!{M$Xf6!#<O+!#75-3IQ!{a+3XO2S3Y!{a&!s^$Z!{a/3SQ3WQ3YQ3Z!uX19!uX81Q2i!s0$!uVB7!uV$H1oi2I1zn10112H00021112I0!#^<$Hi2J2md!s2$Jf1f0O2i2K1pn200112K00012112I12H!sK$Kf0O1f0!ts,3!t]$=O1!tY>1O7e!tO2K00i2L1!s{%Li2M1g!s1$Mi2N2mm!s2$Ni2O2m!#mi$Oo").
Qed.
Lemma xmem_scalars : forall m0 mm, isl_scalars DPImg.psegs is6_LENFIX is6_DISTFIX m0 S (ISP ZP WB) s ->
  isl_scalars DPImg.psegs is6_LENFIX is6_DISTFIX (xmem m0 mm) S (ISP ZP WB) (match mm with None => s | Some (md, _) => iset_mode s md end).
Proof.
  intros m0 mm H. destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; [| | exact H].
  - apply isl_upd_mode; [| lia | unfold isl_SIZE; lia]. unfold isl_scalars. fwo. exact H.
  - apply isl_upd_mode; [exact H | lia | unfold isl_SIZE; lia].
Qed.
Lemma xmem_agree : forall m0 mm, agree_out LF mem m0 -> agree_out LF mem (xmem m0 mm).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "##{3p%1p%2p%3p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LS19Q10Q11Q!sJ':O1pB1000Q19g005BS1;g005bS1<Q19Q1<O1O2S1=!sh$o4S1>g010Ap,2spp,2P0g008\Q1<g00:4p,1c!sW%?p,2ZPp,1SO5S1@p,3memf1O3!s|$=Q!sn$1OS1AQ1;Q1<Q1<O2S1Bg00GLS1C!s9%!t5$g00E3S1D!ul21:S1EQ1EQ!ur'FO1!s$%S1GO1S1HO4S1IQ1AQ1BQ!sx-P0Q1?O4S1J!sB5ZPQ!t7,!t%'O1S1KO1S1LO4S1M!s\2g00D6S1N!sd0!sU$OO1O2Q!s\%P!s\2Q!sW2OO1S1QO1S1RO2S1S!s>$5O1S1TO4S1U!se71SQ1TO2S1V!sT$!xj$WO4!sQ;!t7%Q!uH$!te%g00PIS1XQ1BO1O3S1YO3S1ZO3S1[O3S1\O3S1]O3S1^O3S1_!x4%g00EQS1`f3f0O2O3f1!x?$!x4%!yI%Q1>Q!sU'Q1`f5g00FjS1aQ1=!s[$2O3f0!sW09!s4$!s]19Q!sX$!uA'!sQ%f2f0O4!sj-g011oS1bQ!to-I@f:g00JHQ1S!zy$KRS1cg00LOS1dQ!s%7g00Ln!yY,e!s1,fg00MMS1gf0!{C%hO3Q1VQ1cQ1ef3O2S1iQ!tN-f:Q1SQ1hf8g00bCS1j!wC'!zh&kg00bkS1lp,1s!sy%mg00dLS1ng00CXS1oQ1kO2S1pg00C<S1qQ1oQ!sW,Q1nQ1og00dhS1rQ1k!sB-S1sO2!~4%S1t!s/'uQ!sj&!s}$vg00eES1wg00eaS1x!si/f1O3pB0000i202HapB0120S1yQ1vQ1w!so'!t4+pB1!sF$zQ1j!sn$DQ!}P&EQ!}L%S1{O1S1|O1S1}O2S1~Q1p!sn'}!uE'Q!u@&}O2S20!u:+2!#4Q%S22!tO'!t}%}!tw,!tq&23!tq0!sk,!tq&24!tq-6O1S25O2S26!t\,25!t\2!sH%7!t\,8!s/'9!t\025!t\5:!t\17!t\3;!t\%g00fES2<!x/+2=!t_-<!xb1!te'!sT->!tk,?!s/'@!tk1<!xH3!tq'A!tq1>!tq3B!vO-7O1S2CO2S2D!tn-C!th3!sH$E!tb,F!s/'G!tb1C!t\5H!t\1E!t\3I!t\-{O1S2JO2S2K!t\-J!t\3!sH$L!t\,M!s/'N!t\1J!t\5O!t\1L!t\3P!x,+gcS2Q!wW,R!t_-Q!x,9!sT-S!tk,T!s/'U!tk1Q!x,;V!tq1S!tq3Wf1g00]4S2Xg00iEg00ikQ!~e&O2Q1peS2YO1S2ZQ2Tf4Q!s3%[Q2Mf7!s3&\Q2Ff:!s3&]Q2?f=!s3&^Q28f@!s3&_Q21fC!s3&`Q1tQ1<Q1Xg00PiS2aO1g00QUS2bQ!s3&RSQ1<f!uy$cg00SOS2dQ1<!sB$SmS2eg00TQS2f!s;'U<S2gg00U[S2hQ2hg00V;S2ig00W?S2jQ!sQ&Q2gQ!sG$Q!sB%cS2k!#=?$YTS2l!tf$oO2S2mg00jLS2ng00Y1!s>$3O2S2oO4g00Z^S2pO7S2qg00[>S2rQ2hO1Q!t79Q!t2$Q!sz$Z7S2sg00XNS2!u}$2oQ!tF&RO2O3S2uO4Q2pO7O8g00[`!sw,iO2S2vg00\Bf0f2Q!w~$]NS2wg00]nS2xO2g00^NQ!s8$^hf0f2O2Q2xO3dg00_T!uU%f1O3O4S2yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yw$4!sr$nQ1of0O2S2z!#7Y&Nf1!uA$S2{!z004f0!#C~%4HZP0O2i257__arith!t-$5i267__sat78!s7$6i27!s7&6!s7$7i28!s7&4!s7$8i29!s7&2!s7$9i2:!s7&0!s7$:i2;!s7%6!s{%;i2<!s7&!s{%<i2=!s7&5!s7$=!s='>!s=&7!s7$>!se'?!s=&9!s7$?!t5'@!tF&1!s7$@!t]'A!s=&3!s7$A!u,'B!s=&!tA%B!s+$7i2C!s=&!tA%C!s+$6g00NdS2|g00@QS2}Q1fQ2}!w6$NQ1Sg00DSS2~!#?h$Q2EO2i2D1n!wm$DQ1mQ1uQ1yQ1zQ1~Q22Q23Q24Q26Q29Q2:Q2;Q2=Q2@Q2AQ2BQ2DQ2GQ2HQ2IQ2KQ2NQ2OQ2PQ2RQ2UQ2VQ2WQ!~p$Q!~i$Q!~b$Q!~[$Q!~T$Q!~M$Q!~F-!~4$Q!~<&Q2cQ!~'&Q2e!|=9!|T@!|D2HO2O3Q!}^$k3S30!sD$!sA%kO2S31Q11Q1|O1O3S32!|j&Q!}gI!t9%u!sv'TO2S33O3S34Q2sQ!t:%31Q18O3S35!}n+Q2vQ2y!x'$!x|%!z[%3!|G1Nf0!u4$Q20O2!x<&2{!t4$!#:}2!|J11O!sv%!yR%!|%&!yo%!z4%!s+$:!s+$;!s+$<!s+$=!s2->!sD-?!sV-@!sh-A!sz-!z`&!s+$!zU&!z?+Q2~Q1fO1S36O2S37!u4$eg00`MS38Q1:Q1hO2S39g00`mS3:Q1fQ!#GX'3;O6Q2|Q!{>'g013CS3<Q1_!t&%!sN$!vZ%Dg014RS3=Q1IQ1^Q1SQ36Q3=Q1JQ1]!s5-MQ1\!s5-PQ1[!s5%g015gS3>Q1SQ1TQ1Z!sL&!|4~!|4e!zb@uQ2sQ!#9''!z9Fq!z9&RO2S3?Q3?!z%$!y{,O!s_%!yt~!ytLSQ1SO2e!wd~!wd~!~{$!#3/$4!wdQQ3?!#3s%@Q3@!we~!wea37!~^&1TO2O2eO7O5!s$%Q!}u+36O3eQ39Q3;O6O9!#:+~!#:+{q!#8|Im!}@$!#:=&!#8w$A!#8cM!#Az1!xo$B!#8V41Sp,3HS0!#8T~!#8TLS3C!#7d&e!#?|,VQ!#?w/!#7d$S3!#?u~!#?u~!#?uL!#bi-E!s/'G!#[w&!#[}%3E!#@C%Q!#?xW3A!t<'WO2O3S3FQ2sQ!#?gW3E!#?g03B!s{$!#?g7!z7&!#?e~!#?eUVQ2~Q1eO1S3GO2S3H!#?e$S3IQ!#?c%iO2S3JQ3:!#_y&3K!#?Y+!zs$!#4]%V!#?T1S3LQ!#?R+VQ3G!#?R,!s5+!#?R$!s5+!#?R$!s5+UQ1Z!s5'>Q1VQ1WQ1Y!s8&!#:v~!#:v~!z@$sQ!#54'!#?\MTO2S3MQ3M!#:u-1S!#?[~!#?[QVQ1V!#?[~!#?[~!#?[$!~m%F!#?[RM!~Y$S3NQ3N!wd~!wd`3H!~S&1W!#?Z1!#?\+VQ3GO3eS3OQ3JQ3K!#?_$!#mU0:!#mU73!s<$<f0O2!#m]&ei2E1!#i]$Ef0O1!#l;/8!#lY+1O2S3Pf6Q!#;V-3DQ!#45'3PO2S3Q!#45%!sU$R!#45-3LQ3OQ3QQ3R!u#78!u#81Q2r!s0$!t}-F1oi2G1zn10112F01021112G0!#ZW$Fi2H2md!s2$Hf1f0O2i2I1pn200112I01012112G12F!sK$If0O1f0!t_32!tI$=O1!tE$!t;2I0!#rF$@!sV-f!sP%i2J1H!t#$Ji2K2mm!s2$Ki2L2m!#cB$Lo").
Qed.
Lemma xmem_grows : forall m0 mm x, m0 x <> None -> xmem m0 mm x <> None.
Proof.
  intros m0 mm x H. destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; repeat apply wbytes_grows; exact H.
Qed.
Lemma xmem_msg_some : forall m0 md a, cell DPImg.psegs (xmem m0 (Some (md, Some a))) (ZP + 48) 8 (msg6p_addr a).
Proof.
  intros m0 md a. cbn [xmem brk_mem]. cwo. apply cell_write_same; [lia | cbn; lia].
Qed.
Lemma xmem_msg_keep : forall m0 mm v, match mm with Some (_, Some _) => False | _ => True end ->
  cell DPImg.psegs m0 (ZP + 48) 8 v -> cell DPImg.psegs (xmem m0 mm) (ZP + 48) 8 v.
Proof.
  intros m0 mm v Hmm H. destruct mm as [[md [a|]]|]; cbn [xmem brk_mem]; [destruct Hmm | cwo; exact H | exact H].
Qed.

(* [comment removed for export] *)
Local Notation EXM m fin fout hold bits := (exit_mem6p m ZP S I0 P0 (x_last X) (x_end X) fin fout hold bits).

Lemma exit_out : forall m g fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits ->
  cells DPImg.psegs m P0 1 1 ON g -> cells DPImg.psegs (EXM m fin fout hold bits) P0 1 1 ON g.
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#$ktp%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005bS1:Q1:!s7%Q!s2$!s%%g00BaS1;g00C<S1<g00CXS1=f2O2S1>Q1<f2g008\S1?!sU%:4p,1cO1O2S1@O2O2Q1;Q1<Q1=f4O2Q1<f4Q!sR&17;!sR'!sO%>g00kVS1Ag007OS1Bf8p,2P0g00E3S1CQ13!uC$LOS1Dg00LnS1EO1Q1@f7O7g00l_S1FQ1Bg00I@S1GQ!s%-f9g00JHS1Hp,2ZP!so$KRS1IQ1D!s%:EO1!s$%S1J!s1,Kg00D6S1Lp,2I0g018ZS1Mf7g0197f4Q1C!w'$S1NO!vD$OO2S1PO2S1QO3S1RQ1HQ!sc$ZPQ1NO2S1SO1Q1IQ1Jg019TS1TQ1LQ1Cg001:S1U!xZ$!xR$O1Q1Mg01:kg00<ep,1sp,1cp,1rO3S1VO1S1WQ1O!vo$1S1XO2S1YO3S1Z!tD0C!y[-U!t&&S1[!s,%\O1S1]O2S1^!tf&K!s`%P0f6O2S1_O2S1`O3S1a!s|3!z5$bO2S1c!uJ'Q!uE'Q!u@&7!u@/<GQ!u,%df6!u+'eO2S1fO3S1g!t-'1S!u'-\!wP'hO2S1i!ts'g01=bS1jf5g00dhS1k!sZ'!uV&lQ1jf4!w:&m!wc%nO2S1oO3!uU$Q!yy&!xk'Q1@f8!tN5!vS%[!y$'O1S1pO2S1q!ug'mO2S1rQ!zI$Q1g!t&?iQ1o!sO'a!sO?cQ1f!sO'Z!sO?^Q1`!sO'R!sO?SQ1Y!sO%f9!sN=!xJ&Qf0g00bCS1sQ1lg00bkS1tp,1s!~I%ug00dLS1vQ1=Q1lO2S1w!~U%Q!sM,Q!sE&kQ1l!s=-S1xO2!#4&$S1y!s/'z!se'!ss${g00eES1|g00eaS1}!si/f1O3pB0000i202HapB0120S1~Q1{Q1|!so'!t4+pB1120S20Q!uD$!zZ'!s%/!yI%2!xM%22O1S23O1S24O2S25Q!uS+24!uM2!sH%6!uG+27!s/'8!t\'!u2$24!u+,!t~&29!t~0!sk,!t~':!t~'bO2S2;!tT,1b!v{3!sH$<!tT,=!s/'>!tT01b!tT5?!tT1<!tT3@Q!xr'fES2A!x4+2B!v5-A!xb8!sT/C!tk,D!s/'E!vA1A!xM3!tq'F!tq1C!tq3G!xG-7O1S2HO2S2I!tn-H!th3!sH$J!tb,K!s/'L!tb1H!t\5M!t\1J!t\3N!t\,!y`%OO2S2P!t\-O!t\3!sH$Q!t\,R!s/'S!t\1O!t\5T!t\1Q!t\3U!x,+gcS2V!wW,W!t_-V!x,9!sT-X!tk,Y!s/'Z!tk1V!x,;[!tq1X!tq3\f1g00]4S2]g00iEg00ikQ!~j&O2Q1weS2^O1S2_Q2Yf4Q!s3%`Q2Rf7!s3&aQ2Kf:!s3&bQ2Df=!s3&cQ2=f@!s3&dQ27fC!s3&eQ1yg00PIS2fg00PiS2gO1g00QUS2hQ!s3&S1S2iQ1:!s3%OS2j!s3'W?S2kg00TQS2l!s;'U<S2mg00U[S2nQ2ng00V;S2og00WcS2p!#Am$YTS2qQ1:!#7&&O2S2rg00Z7S2sQ2rO4g00Z^S2tO7g00[`Q!t0&Q2oO2S2ug00\Bf0f2Q!vS$]NS2vg00]nS2wO2g00^NQ!s8$^hf0f2O2Q2wO3dg00_T!tF$=f1O3O4S2xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!x5$!#90&!u4'f0i247__arith!sN$4i257__sat78!s7$5i26!s7&6!s7$6i27!s7&4!s7$7i28!s7&2!s7$8i29!s7&0!s7$9i2:!s7%6!s{%:i2;!s7&!s{%;i2<!s7&5!s7$<!s='=!s=&7!s7$=!se'>!s=&9!s7$>!t5'?!tF&1!s7$?!t]'@!s=&3!s7$@!u,'A!s=&!tA%A!s+$6i2B!s=&!tA%B!s+$5Q1<g00DSS2y!#EL+!vh,eS2zQ1uQ1zQ1~Q20Q25Q28Q29Q2:Q2;Q2>Q2?Q2@Q2BQ2EQ2FQ2GQ2IQ2LQ2MQ2NQ2PQ2SQ2TQ2UQ2WQ2ZQ2[Q2\Q!|K$Q!|D$Q!|=$Q!|6$Q!|/$Q!|$$Q!{y$Q1:Q2f!{e$Q!{m,RSS2{Q1:f!zj$|Q!{m,SmS2}!z^,mQ!{^$Q2oQ2k!s=9p!t1$!{f%=O2S2~g00jLS30g00Y1S31!sA$3O2S32O4Q2tO7S33g00[>S34Q2nO1!t'B~Q2sQ!sc+O8Q2uQ2x!wH$!xA%!yx%3i2C4__x1pB012CS35!tH$vQ1=f0O2S36!#4d$f1!#4c/CS37f0p,2P0p,3HP0O!su%!{-%!xt%!zN%!xi%!zk%!yy%:!s+$;!s+$<!s2-=!sD->!sV-?!sh-@!sz-!y|&!s+$!yq&S38!yQ~!yQJ!yT95S39!sA$!yZ$2O2S3:f1Q!#6X%O4!yf'Q!yaVg00XNS3;Q1:Q32Q!yT&!#J#%2S3<O3S3=Q!yt$k3S3>!z=-lO2S3?Q11Q23O1O3S3@!yJ&Q!z#H!tD'g00n4!s~$rQ3<O3O3S3A!zB$!t<$3?Q18O3S3B!zPD!zH%i2D4__x2!s4$D!vv&1vQ1Lf0!}9$3CQ26O2!z]$Lf1g00nWS3D!#3O&f2O!w'$E!#@/2C!s+$Df0Q1@!{#,1O!#5$$!{#~!{#IF!{#~!{#G35Q!~9&ZPp,4HZP!~e$G!tn$!v<~!v<Gg00NdS3Hg00@QS3IQ1KQ3I!xp%!#Nv$2yf0!{Z%J!xf$i2E1n!yY$E!#9J~!#9JWQ!#9;+!~SW!}0+Q!#B#+!#^k,2!#T\+3KO1S3LO2S3MO3Q30Q!~B+S3N!~EQ!t;'NO2S3OO3S3P!~C$!~5K!}|-Q3LO2!}z$S3Q!}}'!t$&R!}l4!zQ0!xP$S!s~$!zQ~!zQG!z;1Q1!w1$TO2S3U!u9$eg00`MS3VQ19Q1QO2S3Wg00`mS3XQ1KQ1PO2S3YO6Q3HQ!{8'g00`3S3Z!t'+P0Q!#50+Q!#bF$S3[!#`g$2S3\Q1<Q3J!sP$O2O2!{X'!#c_&!z83!#:%$!#9w${Q1:f3O2O4S3]!zOBg00V[S3^!zkV=!y=$!#:8$U!#:8'_!zF+`!z>H_Q!{%$!#@i/7S3a!{'+!tjX!#:F$!tZ'!tWK!{d$b!tZ2!{fC!#:m$i2F4__x!s:%F!wn,!xa%3C!#>^$c!{{&2!|8$f!xH$S3d!sL'Ef3!#;E'3!|F&ef1!xn%!#;52!s+$F!|S&!#;@+5Hd_PZO4S3!#Ll$4Q3ZQ!ye&U!ye+S3geQ!s&$WQ3YO6O@Q2zQ38Q!#:L~!#:LG!#6TW33Q!#GjNP!#51M!#GU&Q3R!wL1Q!#<0~!#<0L!#3l&J!#;~'Q1S!#;|,h!#6v%!#;w~!#;w~!#:mQP!#<&,4O1S3iO2S3j!#3h%!#:rN!#:`&Q3RQ3iO2!#:^3Q!#:N~!#:NR!xc%Q1JO1S3kO2S3l!#:L$Q!#:G%YO2S3mQ3XQ1JQ1XO2S3n!#:B+!yT$!#44%[Q1SO2S3o!s4$h!#9yL!#9bBQ!#7|hb!#7|NbQ!xk+!#7yR!#7q3!#7N+Q3e!#7O&Q3e!y5$!#7M@Q!#74/!vx%l!#74,peQ!s&$mQ3n!#74~!#74~!#74Z!#E^1]O2S3qO3S3r!#7MV!#EI$!sk$s!#7W~!#7Wc!#LW+Q1^!#7W,t!#7W~!#7W~!#7WXrQ3O!#7D_sQ1N!#7D~!#7Dh^Q!#Jb$u!#7<0`O2S3vQ!#JX%_O2S3w!#JX0!#7<,^O2S3x!s4$t!#7<~!#7<W!#Gk'!}q$y!#7JNy!xq,!#7Jn!#Gk$!~h$z!#7T+z!yE$!#7TN!w8%u!#7T,{eQ!s&$vQ3w!#7T~!#7T~!#7TibO2S3|O3S3}!#7T\!sk$~!#H,~!#H,oc!#7T+40!#7T~!#7T~!#7TX}Q!#Gra~!#Gr~!#GrkcQ3kO2S41!#7T0fO2S42!#Gj&eO2S43!#Gj;cO2S44Q1<Q40!#7T~!#7T`|O3S45!#7TM45!#Gxx!#7T$bO2S4!#lr'Q46!#H&R!w8&1!#7T+47eQ!s&$2Q43!#7T~!#7T~!#7TihO2S48O3S49!#7T\!sk$:O!#fJ31Sp,3HS0O2S4!}H%!#H8~!#H8Yi!#7b,<!#7b~!#7b~!#7b%!#7WF!#mb7!$E\$2Q3K!$CH+O1O1S4=O2S4>!#mi24?!#8sN49!#IIX!#m[&4=!#m[&4@!~f':!#I[8!z5-!x@$!xs%!#9;~!#9;Mi!#Ii$4B!#9;0oO2S4C!#Ii&nO2S4D!#Ii;iO2S4EQ1<Q4<!#9;n!#908!#kyK!y9$!#8P0S4F!#:7n!#4T$G!#:7NG!#JemZQ!#kr,4=!#kr'4H!#:P2hO2S4I!#:P+I!#J~E!zu%!#kz1SO4S4J!tj$!#:h$!xe%B!#:h,KeQ!s&$CQ4D!#:h~!#:h~!#:hipO2S4LO3S4M!#:h\!sk$N!#E`1!#:Z~!#:ZT!#K>-q!#:Z,O!#:Z~!#:Z~!#:Z%!#9IQM!#K>X!#97+N!#K>9!#9%~!#9%Tq!#K>%P!#9%0rO2S4Q!#K>&mO2S4R!#K>;qO2S4SQ1<Q4O!#9%m!#8,q!}q$T!#8,NT!#K>l!#7l4!~h$U!#7l+U!#K>F!#7T/!w8%P!#7T,VeQ!s&$QQ4RO6O@Q1AQ1Bg01>!$\]$ZP!#@K$2I!#P-$Q1WQ1df7f6f5f4O;!s;&!$]$5O7ei2G1H!uN$Gi2H2Hb!s2$Hi2I3Hfi!s3$Ii2J3Hfo!s3$Ji2K4bits!s4$Ki2L4hold!s4$Li2M4fout!s4$Mi2N3fi!$5z$Ni2O1g!s1$Oi2P1m!s1$Po").
Qed.
Lemma exit_scalars : forall m s1 fin fout hold bits, 0 <= bits ->
  isl_scalars DPImg.psegs is6_LENFIX is6_DISTFIX m S (ISP ZP WB) s1 ->
  isl_scalars DPImg.psegs is6_LENFIX is6_DISTFIX (EXM m fin fout hold bits) S (ISP ZP WB) (iset_bits (iset_hold s1 (hold mod 2 ^ (bits mod 8))) (bits mod 8)).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#$?up%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g01?Vg005bS1:Q!s%'g00C<S1;g00CXS1<f0O2g01A<S1=g007OS1>g01BNS1?g01CbS1@f6p,1Sg01E7p,2ZPp,2WBO2S1Af5O7g01FGQ1>Q1?Q1@g00I@S1BQ!s%-f7g00JHS1C!se$!u-$KRS1Dg00LOS1EQ!s%7g00LnO1!s$%S1F!s1,Gg00D6S1Hp,2I0g018ZS1If5g0197f2g00E3S1J!v1$S1KO2O2S1LO2S1MO2S1NO3S1OQ1CQ!sh$ZPQ1KO2S1PO1Q1DQ1Fg019TS1QQ1HQ1Jg001:S1R!w`$!wX$O1Q1Ig01:kg00<ep,1sp,1cp,1rO3S1SO1S1TQ1LO2O2O1S1UO2S1VO3S1W!tD0J!xa-R!t&+O1S1XO1S1YO2S1Z!tc&G!s]%P0f4O2S1[O2S1\O3S1]!sy3!y8$^O2S1_!uG'Q!uB'Q!u=&7!u=/<GQ!u&%`f4!u%'aO2S1bO3S1c!t-'1S!u$-X!tz&2!tm'g01=bS1df3g00dhS1e!sT'!{'&fQ1df2!w1&g!wZ%hO2O3!t$%Ag01GZf6Q1hO2S1iQ1gg01I:!yo+Q!w#$SQ1A!sK$g01JMS1j!sF$]!z^&KcS1kg01M4!sZ%f6Q1Ap,1SO5S1lg01NCS1mQ1_Q1bQ!sb&W!s|%kQ1lQ1mQ1ZQ1\!sB'O!sB2PQ1V!sB%f7!sA0!wD&Nf0g01ORS1ng00bCS1oQ1fg00bkS1pp,1sO1O2S1qg00dLS1rQ1<Q1fO2S1sQ1;!s4$!sM+Q!sE&eQ1f!s=-S1tO2!~@%S1u!s/'v!se'!ss$wg00eES1xg00eaS1y!si/f1O3pB0000i202HapB0120S1zQ1wQ1x!so'!t4+pB1!sF${Q!uD$!y\'!s%/!xQ&|!s,%}O1S1~O1S20O2S21Q!uS+20!uM2!sH%2!uG+23!s/'4!t\'!u2$20!u+,!t~&25!t~0!sk,!t~&26!t~'^O2S27!tT,1^!v{3!sH$8!tT,9!s/':!tT01^!tT5;!tT18!tT3<Q!xr'fES2=!x4+2>!v5-=!xb8!sT/?!tk,@!s/'A!vA1=!xM3!tq'B!tq1?!tq3C!xG-7O1S2DO2S2E!tn-D!th3!sH$F!tb,G!s/'H!tb1D!t\5I!t\1F!t\3J!t\-}O1S2KO2S2L!t\-K!t\3!sH$M!t\,N!s/'O!t\1K!t\5P!t\1M!t\3Q!x,+gcS2R!wW,S!t_-R!x,9!sT-T!tk,U!s/'V!tk1R!x,;W!tq1T!tq3Xf1g00]4S2Yg00iEg00ikQ!~j&O2Q1seS2ZO1S2[Q2Uf4Q!s3%\Q2Nf7!s3&]Q2Gf:!s3&^Q2@f=!s3&_Q29f@!s3&`Q23fC!s3&aQ1u!#?7$PIS2bg00PiS2cO1g00QUS2dQ!s3&RSS2eQ1:f!v%$fg00SOS2gQ1:!sE$SmS2hg00TQS2i!s;'U<S2jg00U[S2kQ2kg00V;S2lg00W?S2mQ!sQ&Q2jQ!sG$Q!sB%cS2n!tc%YTS2oQ1:Q1<O2S2pg00jLS2qg00Y1S2r!sA$3O2S2sO4g00Z^S2tO7S2ug00[>S2vQ2kO1Q!t:9Q!t5$Q!s}$Z7S2wQ2sO4Q2tO7O8g00[`!s\,lO2S2xg00\Bf0f2Q!wn$]NS2yg00]nS2zO2g00^NQ!s8$^hf0f2O2Q2zO3dg00_T!u=%f1O3O4S2{i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yg$4S2|!su$rQ!#D'$S2}!yq%f1!yp04S2~f0p,1Sp,3HS0O2i257__arith!t#$5i267__sat78!s7$6i27!s7&6!s7$7i28!s7&4!s7$8i29!s7&2!s7$9i2:!s7&0!s7$:i2;!s7%6!s{%;i2<!s7&!s{%<i2=!s7&5!s7$=!s='>!s=&7!s7$>!se'?!s=&9!s7$?!t5'@!tF&1!s7$@!t]'A!s=&3!s7$A!u,'B!s=&!tA%B!s+$7i2C!s=&!tA%C!s+$6S30Q1qQ1vQ1zQ1{Q21Q24Q25Q26Q27Q2:Q2;Q2<Q2>Q2AQ2BQ2CQ2EQ2HQ2IQ2JQ2LQ2OQ2PQ2QQ2SQ2VQ2WQ2XQ!}w$Q!}p$Q!}i$Q!}b$Q!}[$Q!}T$Q!}M'Q2b!}6$Q!}>&Q2fQ!}&&Q2h!{99!{P>g00XNS31!t$$sQ!|h&!#F?1!#L42Q!#>P$O1O1S32!s1'!s7'3O2O3S34Q!}J$k3S35!t+$!t%%fO2S36Q11Q1~O1O3S37!|n&Q!}PH34Q2wQ!sy%36Q18O3S38!}Y+Q2xQ2{!wu$!xn%!zM%3!|2%!|/'Hf0Q33O2S39Q22O2!|7$Hf1!s;&:!#:]24!|?-!|\$212!yG%!{v&!yd%!z%%!s+$:!s+$;!s+$<!s+$=!s2->!sD-?!sV-@!sh-A!sz-!zU&!s+$!zJ&!u%%!#F'$mO2S3;!u'$eS3<!zb~!zbG2|Q!#3h$2ZPp,4HZP0O2S3!uv%!vT~!vTGg00NdS3>g00@QS3?Q1GQ3?!vj'2ZPg00DSS3@f0O1O2S3A!vt$i2D1n!yY$D!~_~!~_~!~_=Q!~Z532O1S3BO2S3CO3Q2qQ!}Z+S3D!}]J!s|2KO2S3EO3S3F!}v$!}hXBO2!}e$S3G!}h+!t$%H!}h8!z?+!x9$I!s~$!}m~!}mO2ZPQ3@Q1GO1S3JO2S3K!}v%g00`MS3LQ19Q1NO2S3Mg00`mS3NQ1GQ1MO2S3OO6Q3>Q!z~'g00`3S3PQ1;Q3;!#Z&$2S3Q!s6$!#S-$2O2!z~':!y[6g00R!#7L$eQ1:f2O2f1g00S1!xN$O4S3R!y{Bg00V[S3S!z?\!#C?$!#VV%2S3TQ!z<%!#B`,!#8hGT!zi+UO7S3V!zn+!tj:3U!tmG3TQ!z}%W!t`0!{#Ei2E4__x!wD%E!wD&!wq%!#9h$BO2f0!#9y$39f1O!{F$X!sI&3!wR$!sS&!#Y[%3Y!sL%!{T/!s+$E!{Z+1Sp,5Hd_ZSO3S3Z!t^$5!tD+p,1S!#;0%[!yC&!t:$K!y@%S3\O2S3]eQ!s&$PQ3QQ3\O2eQ3MQ3OO6O?Q1nQ30Q!#9a~!#9aG!#5dXu!#4qH2p!yf$F!#4XM!#HA&Q3H!wf1Q!#;E~!#;EL!#3;&F!#;;'Q1PQ!#;4+^!#6E%!#;/~!#;/~!#:<P3F!#Fn,4O1S3_O2S3`!#3|$!#:AO!#:/&Q3HQ3_O2!#:,3Q!#9u~!#9uR!xc%Q1FO1S3aO2S3b!#9s$Q!#9n%VO2S3cQ3NQ1FQ1UO2S3dO!yT1!#9d&Q1PO2S3e!s4$^!#9bFQ!#9BCQ!#7\D!#8XFW!#9,H!xz%WQ!xg'!#8'M!#7{0!#7[+Q3Y!#7\&Q3Y!y$$!#7Z:Q!#7E13[!vp$!s1$b!#77&fO2S3geQ!s&$PQ3eQ3f!wu$cQ3d!#77~!#77~!#77Z!#E01YO2S3hO3S3i!#7PV!#Ds$!sk$j!#7Z~!#7Zc!#Ko+Q1Z!#7Z,k!#7Z~!#7Z~!#7ZXiQ3E!#7G_jQ1K!#7G~!#7GhZQ!#J4$l!#7?0\O2S3mQ!#J&%[O2S3n!#J&0!#7?,ZO2S3o!s4$k!#7?~!#7?S!#Gx'!}m$p!#7MNp!xm+!#7Mf!#G{$!~[$q!#7W+q!y8$!#7WNZ!#7W%l!#7W&rO2S3seQ!s&$PQ3oQ3r!x5$mQ3n!#7W~!#7W~!#7Wi^O2S3tO3S3u!#7W\!sk$v!#H3~!#H3o_!#7W,w!#7W~!#7W~!#7WXuQ!#Gxav!#Gx~!#Gxk_Q!#Gp$x!#7W0bO2S3y!#Gp&!sH$z!#Gp;_O2S3{!s4$w!#7W~!#7W\!}m$|!#7WN|!#G~o!#7W$!~[$}!#7W+}!#H0S_!#7W%x!#7W&~O2S40eQ40!#7W${Q3~!x5$yQ3z!#7W$=!$3y7O7e!#7o$O;!s-+!sQ-g01>Bf7!#Z6,2I0p,2P0Q1TQ1`f5f4f3f2O;p!$5E'PjQ1iQ1gO2O7ei2F1H!v-$Fi2G2Hb!s2$Gi2H4bits!s4$Hi2I4hold!s4$Ii2J4fout!s4$Ji2K3fi!#i4$Ki2L2s!#y#$Li2M1m!s1$Mo").
Qed.
Lemma exit_zs : forall m fin fout hold bits, 0 <= fout <= ON -> 0 <= fin <= IN -> 0 <= bits / 8 <= fin ->
  cell DPImg.psegs (EXM m fin fout hold bits) (ZP + 0) 8 (I0 + (fin - bits / 8))
  /\ cell DPImg.psegs (EXM m fin fout hold bits) (ZP + 8) 4 (wrap32 (5 + (x_last X - (fin - bits / 8))))
  /\ cell DPImg.psegs (EXM m fin fout hold bits) (ZP + 24) 8 (P0 + fout)
  /\ cell DPImg.psegs (EXM m fin fout hold bits) (ZP + 32) 4 (wrap32 (257 + (x_end X - fout))).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#%1xp%1p%2p%3p%4p%5p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000S1:g005bS1;Q!s%'g00BaS1<g00C<S1=g00CXS1>f2O2Q1=f2g008\S1?!sR%:4p,1cO1O2O!sG$<Q1=Q1>f4!sT%4Q!sO&17;!sO8g0197S1@!s~$E3S1A!tu$S1BO2S1C!sl$Q1Cf5O2O2g00NdS1DQ1;p,2ZP!u$$<g01RJS1Eg007OS1Fg00I@S1GQ!s%1f8g00JHS1H!sb$!v9$KRS1Ig00LOS1JQ!s%7g00LnO1!s$%S1K!s1,Lg00D6S1Mp,2I0g018ZS1Nf7Q1@f4Q1BO2O2S1OO2S1PO2O3S1QQ1HQ!sV$ZP!sG$S1RO1S1SQ1IQ1Kg019TS1TQ1MQ1Ag001:S1U!x\$3!tC'VQ1Ng01:kg00<ep,1sp,1cp,1rO3S1WO1S1XQ1O!w'$1S1YO2O3!tD0A!yZ-U!t#&S1Z!s,%[O1S1\O2S1]O1S1^!tf$L!sc%P0f6O2S1_!sy7!z1$`O2S1aO1S1b!uG%Q!uB'Q!u=&7!u='c!u=%<GQ!u&%df6!u%'e!t-/1S!u$-[!sd'fO2S1gO1S1h!tp%g01=bS1if5g00dhS1j!s]'!uV&kQ1i!w[&S1l!zA%!t4:!v6%Z!xV'O1S1mO2S1nO1S1o!uO'l!x@%pf0!v?$PO5!{8$EQ1FQ1pQ1R!sL$Y!s=3]!sT$_O5!s:-a!sQ$eO!{H$O2i201zpB0120g01SRS1q!sS'!{847Q!{3+!wq/I0Q1Nf6Q1@f3!zG+rO2S1s!u,%tQ!z2'!wi'VQ1NQ1XQ1r!wN'uO2S1vO3S1wQ!xx45O2S1xO2S1yO3S1zQ!xa3c!sv$d!}m%O1S1{O2S1|O3S1}Q!w}'!w[&jQ!wf%!tz%S1~!u#$20O2S21O3S22Q!w?,~O2S23O3S24!z=&LQ1s!w-/24!wE'uO5S2!s@2!wH%xO5S26!s=-!wK%{O5S27O2S28O2g01SmS29!sI$2!t;-Q1nQ23Q!s@%1}!s@0gQ21!s@'z!s@0aQ1|!s@'w!s@0]Q1y!s@'t!s@0RQ1vg00^NS2:Q1;!}%,>O2S2!#5Z$O3g01UAS2<Q1:!#7:$@QS2=Q1;p-0i211vpB1121i221w!s1$2S2>i231a!s4$3S2?Q2:Q1:O1S2@g01V<S2AQ1;Q2>!s?$;O1Q2AQ!sz'!su%Q2:Q2=!s@%!s=$!sQ'g01Vcp-0!s%%g01WAS2BO4S2CO4S2DO4S2EO4S2F!wF%O1Q2<g00QUS2Gg01W_S2HO1Q1:Q2?!#:F%2I!t=$GQ2H!}I$2J!tE$:Q2?Q2@Q2FO4S2KQ1Eg01X^!sO'Q2I!sf'L!u7$!s=+Q2JQ2KO4S2Mg01YKQ2LQ!s1$ZAS2N!sO0KQ2N!t8'F!s2$!v6%EQ2N!v14D!sG%!v+$Cg01[8!s1$Bg01[iO3O4!s$+3Q1EO4Q1Fg01\ZS2O!tC+1FO2O8Q1QQ2O!xA$QO!z<&2;g01]F!tP$!w2+^1!wg&!x}%f0O6!yU$LQ2O!tn$LO2Q1PQ1P!sv$;Q1PO2OAi245lemmapB0124g01^`S2P!#3T'!#<R0!#4-$Q!#5D+!#4O'_AS2QQ1Ff7!zx-g00bCS2RQ1kg00bkS2Sp,1sO1O2S2Tg00dLS2UQ1>Q1kO2S2V!#>J$Q!sM,Q!sE&!~z$!sd/WO2!xB'X!s/'Y!se&!ss%Zg00eES2[g00eaS2\!si/f1O3pB0000i252H!ut%5S2]Q2ZQ2[!tV'!t4+!xG$5S2^g01`Tf5!#4Q$2_!#@t%5!#@-%>!s>$!s1'@f7!#6u%!sk+!tv$`Q!v1$!#;W&!s%/!#:F$2a!s,%bO1S2cO1S2dO2S2eQ!v@,d!v:3!sH$f!v4,g!s/'h!uI&!uw&d!uq,!uk'i!uk1f!uk3j!t~'`O2S2k!tT,1`!tT2!sH%l!tT,m!s/'n!tT01`!tT5o!tT1l!tT3pQ!y_'fES2q!xy,r!v5-q!yO9!sT-s!tk,t!s/'u!vA1q!y:3!tq'v!tq1s!tq3w!xG-7O1S2xO2S2y!tn-x!th3!sH$z!tb,{!s/'|!tb1x!t\5}!t\1z!t\3~!t\,!y`$30O2S31!t\,30!t\2!sH%!zn+S33!s/'4!t\030!t\435!t\032!t\236!x,+gcS37!wW+38!t_-7!x,8!sT/9!tk,:!s/';!tk17!x,:3<!tq19!tq3=f1g00]4S3>g00iEg00ikQ!#3W%O2Q2VeS3?O1S3@Q3:f4Q!s3%AQ33f7!s3&BQ2{f:!s3&CQ2tf=!s3&DQ2mf@!s3&EQ2gfD!s3&FQ2X!#=H$PIS3Gg00PiS3HO1Q2GQ3HO1g00RSS3IQ1;f!u|$Jg00SOS3K!#8L%0SmS3Lg00TQS3M!s;'U<S3Ng00U[S3OQ3Og00V;S3Pg00W?S3QQ!sQ&Q3NQ!sG$Q!sB%cS3R!t^%YTS3SQ1;!#?P$3Tg00jLS3Ug00Y1S3V!sA$3O2S3WO4g00Z^S3XO7S3Yg00[>S3ZQ3OO1Q!t:9Q!t5$Q!s}$Z7S3[Q3WO4Q3XO7O8g00[`!s\,PO2S3\g00\Bf0f2Q!wi$]NS3]g00]nS3^O2Q2:Q!s6$^hf0f2O2Q3^O3dg00_T!u;%f1O3O4S3_i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y`$9Q1;!z^%f!|>$`!#8S%1!yf09f0p,2ZPp,4HZP!sO$ai2:7__arith!s~$:i2;7__sat79!s7$;i2<!s7&6!s7$<i2=!s7&4!s7$=i2>!s7&2!s7$>i2?!s7&0!s7$?i2@!s7%68!s7$@i2A!s7&!s{%Ai2B!s7&5!s7$B!s='C!s=&7!s7$C!se'D!s=&!ts%D!t5'E!tF&1!s7$E!t]'F!s=&3!s7$F!u,'G!s=&!tA%G!s+$<i2H!s=&!tA%Hi2I!s7&!u3%I!s+$;S3bQ2TQ2YQ2]Q2^Q2_Q2`Q2eQ2hQ2iQ2jQ2kQ2nQ2oQ2pQ2rQ2uQ2vQ2wQ2yQ2|Q2}Q2~Q31Q34Q35Q36Q38Q3;Q3<Q3=Q!~-$Q!~#$Q!}x$Q!}q$Q!}j$Q!}c$Q!}\'Q3!}J%!}R'Q3JQ!}>&Q3L!{M9!{d>g00XNS3c!t$$WQ!||&!#Q<-2Q!#>M$O1O1S3dO1S3eO2O3S3fQ!}@$k3S3g!sf$!sc%kO2S3hQ11Q2cO1O3S3i!|d&S3jQ!}II!t^2BO2S3kO3S3lQ3[Q!t=&hQ18O3S3m!}k+Q3\Q3_!wy$!z%%!xD%8!|F1Mf0Q3eO2S3nQ2fO2S3o!|Q$Mf1!t9&p!#:m2!|\11O2S3q!t%$:!y6%!yd%!z%%!zF%!s+$?!s+$@!s+$A!s+$B!s2-C!sD-D!sV-E!sh-F!sz-!zr&!s+$H!s+$!z\&!u4%!to$g00DSS3rQ1LO1S3sO2S3t!uD$eS3uO7Q2;Q!#H,'O6O2Q3bQ3u!{C~!{C~!{C$Y!yiJT!yP$l!yBN!#6X&Q3p!x{1Q3a!sR$!xk~!xkMS3vQ1DQ2=Q1K!s+$=Q1MQ1RQ3rf0!#@C$w!xo$i2J1n!uT$J!x]~!x]~!x]$!#3HPl!#5$,4O1S3xO2S3yO3S3z!x~$!#3BN!#3,&Q3pQ!so%{!#3-3Q!~v~!~vZ!xz%Q1KO1S3|O2S3}!~o'~g00`MS40Q19Q1vO2S41g00`mS42!#]Q%2S43O6!yx/g00`3S44Q1=Q3tQ1RO2S45!s4$!#\?$!#Q$$!y~$!xR@g00V[S46!#:SSQ!#8U%!~''!sSB!xX%!#Ca'7!xXE!uS%1Mf0!#8_$47Q47!#S_%MQ47!xm%48f0!#Sd%!#8p+O!#?t$:Q44Q!v4&}!v4+S49eQ!s&$1Q43O6O=!#6}~!#6}~!#6}Y!#=n1\O2O3S4:!#7;V!#=E$\O2S4;!#7E~!#7Eb4<!|K'L!#7E,]!#7E+4=!#3L%!#7@~!#7@~!#7@V4:Q3kO3S4>!#7,\4!#DH%4?!#7,~!#7,l]Q3sO2S4@!#6}%4AQ!#6x%yO2S4BQ42!#m+%2S4CO6S4D!yQ0!#6q+]O2S4EQ1=Q4=!#6qOQ!#6l\!}\+!sSA!x?&!#6lT47!#6o%!~1$F!#6l+F!xT&G!#6lB!v/%@!#6l,HeQ!s&$BQ4C!#6l~!#6l~!#6ll`!#6l$I!#6l\`O2S4J!#6l~!#6lcK!#G36a!#6l,L!#6l~!#6l~!#6l^IQ3yO3S4M!#6l]J!#A+%N!#6l~!#6llaQ3|O2S4O!#6l&P!#6l&!s=$QQ!#Fa%{O2S4RO6S4S!yQ0!#6l+aO2S4TQ1=Q4L!#6l~!#6l/I!#6lHM!#6lb!~1$U!#6l+U!xT&V!#6lB!v/%O!#6l,WeQ!s&$QQ4R!#6l~!#6l~!#6llfO2S4XO3S4Y!#6o\!sk$Z!#\y41Sp,3HS0O2S4[!w[%!{d%!{|-!#6}~!#6};\!#Fk6g!#6},]!#6}~!#6}~!#6}0!#cDN!$7:1!s/$3d!$7@+O1O1S4^O2S4_O3Q3UQ!#d`+4`!#86OYQ3kO3!#83S!#dD&4^O2!#dA$4a!~o'Z!$#:$!#d?6!zD&!xF$b!sz$!#8P~!#8PSg!#H>%c!#8P$!#8M%2!t}$d!#H;%2!|Q$eO6S4f!#H;9gO2S4gQ1=Q4]!#8M5!yV5g00R5!s>$IQ1;f2O2f1g00S!$/H$O4S4h!yvC!#9/Wf!xf$!#uk$!$>r%2S4i!#XsH!yV%iQ!zA%!#9J/S4!#?S+!#ZL]!t0+XO3S4k!teOk!#P;%l!th2!{BCi2K4__x!wt%K!wt&!xH&nf1!#;<&f1!{`$!#;8$S4m!sI'pQ1Mf2!#7+%n!#;j+n!#KX%of1!$0+/129!s+$K!|''2ZPp,5Hd_ZSO3S4!#x'$!#<,$!yg%c!#<,,qeQ!s&$dQ4e!#<,~!#<,~!#<,lmO2S4rO3S4s!#<,\!sk$t!#F'1!#;w~!#;wTu!#Kv6n!#;w,v!#;w~!#;w~!#;w/!#:fQsQ3y!#:fU!#:T+tQ3x!#:T5Q!#:F~!#:FZn!#Kp%w!#:F03O2S4x!#Km&~O2S4yO6S4z!#Km9nO2S4{Q1=Q4v!#:FGQ!#9~E!#8Hp!~-$|!#8HN|!#Qo%}!#8HQ!#8@0!#7x3!~w$~!#7x+~!#Ld$50!#7x:Q!#7c/!w+%!#oT+S51eQ51eQ4xQ4yO6O=Q1qQ25Q28!$M$%22!$O4'!$N61!s>-!$N4/!s>-!$N2/!s>-!$N0$Q!$N0$!s>,3vQ3~O7!s-%Q4<Q!#a~8}!#a~$5!u{$4=Q1R!#R6~!#q=%!#a|Pl!#R6T8Q!#ar&4GQ47!#Qz?!uq&@!uq&S53eQ53!#af/!va%KQ!#Us8}!#Us$5!tI%L!va~!va/!#UqO!vaY!#Ug%4V!vaD!sY%O!va+5eQ55!#U[/!va%\Q!#H/8}!#H/$56!sn$]!va4!#4e~!#4e;!w-%!#EyH4!#z&0!#4I[{Q!#E9&4oQ3p!#45E!vR&c!wB+7eQ57!#Dp/!wB%uQ!#9'8}!#9'$58!sn$v!wB~!wBT!#8sH!#8e%!wBg!#8[%50!wBJ!vR%w!wB+9eQ59!#8O26Q27!#8O,!$`C%!#8O3!s>+!#8O1!s>+!#8O$Q!#8O&!s>'4<Q4AO7!s-%!#4T;4@!#4T%:!#4T&]!#4T~!#7b%!#4TO!#~@+!#4TLG!#4T/F!#4T@:!#4T&!uq$S5;eQ5;!#4T-!va&!#4T94@!#4T%<!#4T&]!|8~!|8J!w-&!#4TN!w--!|8Y4?!#4T-4;!|8G<!#4T&!wB&=eQ5=!#4T-!wB&!#4T94@!#4T%>!#4T&!wB~!wBR!#4TN!wBh!#4T+!wBI>!#4T&!wB&?eQ5?!#4T-!#4K+!$mQ%!#4K3!s>+!#4K$Q!#4K&!s>'4KQ4PO7!s-%!|P=O!|P&@!|P'a!x4~!x4KM!|PUI!x4cN!|P0J!x4G@!|P'!vR$S5AeQ5A!|P0!wB%!|P;O!|P&B!|P'!wB~!wBR!|PP!wBg!|P-!wBHB!|P'!wB&CeQ5C!|P-!$on$!$M,1!$wR'g01>B!$mj%!#aI%I0p,2P0Q1XQ1df6f5f4f3O;S5DQ2;Q!$xU35D!$xU,!s=1!$xR'!s:-!$xO'O2O2O2ei2L2Hb!v,$Li2M3Hfi!s3$Mi2N3Hfo!s3$Ni2O4bits!s4$Oi2P4hold!s4$Pi2Q4fout!s4$Qi2R3fi!$I}$Ri2S1m!s1$So").
Qed.
Lemma exit_agree : forall m fin fout hold bits, agree_out LF mem m -> agree_out LF mem (EXM m fin fout hold bits).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#$}Xp%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005bS1:Q!s%'g00o4S1;g010Ap,2spp,2P0g008\!sE%:4p,1cO1O2S1<p,2ZPp,1SO5S1=p,3memf4O3g011oS1>g011OS1?g005B!t0%O2S1@g00GLS1A!s9%!t6$g00E3S1B!uY21:S1CQ1CQ!u_'DO1!s$%S1EO1S1FO4S1GQ1?Q1@Q!sx-P0Q1<O4S1H!sB5ZPQ!t7,!t%,IO1S1JO1S1KO4S1L!s_2g00D6S1M!sg0!sU$NO1S1OO2S1PQ!sb%Q!sb2Q!s]2!sX$RO1O2!s8$5O1S1SO4S1T!s_71SQ1S!sQ&!xW$UO4S1V!sQ;!t1%R!uK%WO2S1X!te$g00PIS1YQ1@O1S1ZO3S1[O3S1\O3S1]O3S1^O3S1_O3S1`O3S1a!xA%g00I@S1bQ!s%-f5g00JHS1c!uO$!z#$KRS1dg00LOS1eQ!s%7g00Ln!x0,f!s1,g!vA%I0g018ZS1hf4g0197f1!ur$O2S1iO2S1jO2S1kO3S1lQ1c!vv,SO2S1mO1Q1dQ1fg019TS1nQ1M!v-$C!v1$!xV$O1Q1hg01:kg00<ep,1sp,1cp,1rO3S1oO1S1pQ1iO2O2O1S1qO2S!sA%s!t?$P!t2&!u#&P0f3O2S1tO2S1uO3S1v!tf0BQ!}F%wO2S1x!tn'Q!ti37!ti/<GQ!tV%yf3!tU'zO2S1{O3S1|!t-$X!tU'g01=bS1}f2g00dhS1~!xp'!{=%20Q1}!vd&S21!vi$2!s'$3O3!yJ2!{x+I!w_'O1S24O2S25!u/&21O2S26Q1>Q!y5'Q1|Q1XQ23!s;1vQ1xQ1{!s;1sQ1PQ1u!s;1lQ1mQ1r!s;/f5!v^&kf0g00bCS27Q2!s1$kS28p,1sO!tX$9g00dLS2:g00CXS2;Q20O2S2<g00C<S2=Q2;Q!sW,Q2:Q2;Q1~Q20!s=-S2>O2!#5j$S2?!s/'@Q!se&!sx$Ag00eES2Bg00eaS2C!si/f1O3pB0000i202HapB0120S2DQ2AQ2B!so'!t4+pB1!sF$EQ!uN$!xx'!s%%D!w>%FO1S2GO1S2HO2S2IQ2<!sn'H!u@3!sH$J!u:,K!s/'L!tO'!t}%H!tw,!tq'M!tq1J!tq3N!tq'wO2S2O!tT,1w!tT2!sH%P!tT,Q!s/'R!tT01w!tT5S!tT1P!tT3TQ!xo'fES2U!x#,V!v5-U!xU9!sT-W!tk,X!s/'Y!vA1U!x@3!tq'Z!tq1W!tq3[!x:-7O1S2\O2S2]!tn-\!th3!sH$^!tb,_!s/'`!tb1\!t\5a!t\1^!t\3b!t\,!y`%cO2S2d!t\-c!t\3!sH$e!t\,f!s/'g!t\1c!t\5h!t\1e!t\3i!x,+gcS2j!wW,k!t_-j!x,9!sT-l!tk,m!s/'n!tk1j!x,;o!tq1l!tq3pf1g00]4S2qg00iEg00ikQ!~]&O2Q2<eS2rO1S2sQ2mf4Q!s3%tQ2ff7!s3&uQ2_f:!s3&vQ2Xf=!s3&wQ2Qf@!s3&xQ2KfC!s3&yQ2?Q1:Q1Yg00PiS2zO1g00QUS2{Q!s3&RSQ1:f!uy$|g00SOS2}Q1:!sB$SmS2~g00TQS30!s;'U<S3!s-$[S32Q32g00V;S33g00W?S34Q!sQ&Q31Q!sG$Q!sB%cS35!#@z$YTS36Q1:Q2;O2S37g00jLS38g00Y1!t~$3O2S39O4g00Z^S3:O7S3;g00[>S3<Q32O1Q!t79Q!t2$Q!sz$Z7S3=Q39O4Q3:O7O8g00[`!s\,!t3$>g00\Bf0f2Q!wc$]NS3?g00]nS3@O2g00^NQ!s8$^hf0f2O2Q3@O3dg00_T!u:%f1O3O4S3Ai214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!y\$4!sr$!su$0O2S3!yc&f1!yb04f0!#G?%4HZP!sO$Ci257__arith!s~$5i267__sat78!s7$6i27!s7&6!s7$7i28!s7&4!s7$8i29!s7&2!s7$9i2:!s7&0!s7$:i2;!s7%6!s{%;i2<!s7&!s{%<i2=!s7&5!s7$=!s='>!s=&7!s7$>!se'?!s=&9!s7$?!t5'@!tF&1!s7$@!t]'A!s=&3!s7$A!u,'B!s=&!tA%B!s+$7i2C!s=&!tA%C!s+$6g00NdS3Dg00@QS3EQ1gQ3EQ2=!#B1&g00DSS3Ff0!#30$^O2i2D1n!wg$DQ29Q2@Q2DQ2EQ2IQ2LQ2MQ2NQ2OQ2RQ2SQ2TQ2VQ2YQ2ZQ2[Q2]Q2`Q2aQ2bQ2dQ2gQ2hQ2iQ2kQ2nQ2oQ2pQ!~O$Q!~H$Q!~A$Q!~:$Q!~3$Q!~+$Q!}}-!}k$Q!}s&Q2|Q!}b&Q2~!{t9!|3>g00XNS3G!|>$9Q!}H%1FO2O3Q!}B$k3S3H!sD$!}c%!z,$IQ11Q2GO1O3S3J!|i&S3KQ!}NI!t<2SO2S3LO3S3MQ3=Q!t=&IQ18O3S3N!}p+Q3>Q3!xc%!y-%!ze%3!|I01Mf0!u7$Q2JO2S3O!xI%!#Ew&3P!#:i2!|\11O2S3Q!s~$!yd%!|;&!z%%!zF%!s+$:!s+$;!s+$<!s+$=!s2->!sD-?!sV-@!sh-A!sz-!zr&!s+$!zg&!zQ-Q3FQ1gO1S3RO2S3S!u9$eg00`MS3TQ19Q1kO2S3Ug00`mS3VQ1gQ1jO2S3WO6Q3DQ!{N'g013CS3XQ1a!t$'!{N$!vb%Dg014RS3YQ1GQ1`!sH&RQ3YQ1HQ1_!s7'g015gS3Z!#Gi%KQ1^!sR+!|-~!|-d!zTA9Q!#8w-!z'F=f0f0!yb$!y\,O!sS%!yR~!yRJ!{:&2ZPO2e!w\~!w\~!w\$!~q%!#381KO2S3[O3S3\!wuN!~z&!~e$]!s3&!sp$^!x3~!x3`Q3S!#U@+!ty$_O2eO7O5O5Q!}|/RO3eQ3UQ3WO6O9!#:C~!#:C{;!#93I7!y#$M!#8dM!#A}&Q3!#O\04Q3!w1%!xW~!xWH!#7G%f!#?o'Q1mQ!#?h/!#?c~!#?c~3Q!#>SQM!~A'UO2S3`O3S3a!x_$!#>EN!#>3&Q3P!so$!#>13Q!#=y~!#=yR!x[%Q1fO1S3bO2S3c!#=w$Q!#=r%rO2S3dQ3VQ1fQ1qO2S3eO!yL1!~j$!yL-!#=f%Q!#=a&!sA$b!#=_'!s5'!#=X-!s:&!#=V~!#=V~!#=V&M!#=VOQ3]!#=W~!#=WcQ1m!#=U~!#=U~!#=U$!}s%!#=<QQ3]!}n%!#=0~!#=0bcQ!#<{3!|Q%O3eQ3dQ3e!#<y~!#<y~!#<yQ!#Bz1OO2O3S3f!#=7V!#Nf$OO2S3g!#=A~!#=Ac!#V2+Q1P!#=A~!#=A~!#=AafQ!#Tc$h!#=6]g!#yo$!#=6~!#=6ePQ!#T#$i!#=-0uO2S3jQ!#Su%tO2S3k!#Su0!~u'P!#=-<!#Sg/!s5-LQ1^!s5'ZQ1!#=;$]!s8&!#8^~!#8^~!yK$=Q!~{+!#NtM!~s$lQ3l!#8`~!#8`_1PQ1!#Ss~!#Ss~!#Ss%h!#7w,fQ!#Sh$m!#=RRl!$+{%!s1%KO2S3n!#=]~!#=]`i!~@&!tw%o!#=h'!#=j+!#Se'jQ3k!#=j~!#=j~!#=j`w!#=j$p!#=j\wO2S3q!#T,~!#T,ox!#=j~!#=j~!#=japQ!#Sz$r!#=j]q!#Sz~!#SzkxQ!#Sr$s!#=j0{O2S3t!#Sr&zO2S3u!#Sr8x!#=j<x!#Sr0!s5+!#=j$!s5%!#=j-x!#T#~!#T#~!#T#$!#=j$p!#8vN3l!#=m%!~v$v!#=j~!#=jcx!#=j~!#=j~!#=j$!~%%!#=\Sv!#T0%!#=Q~!#=QasQ!#=F7x!#T2&tQ3u!#=F~!#=F~!#=F`W!#=F$w!#=F\WO2S3xO!#{o31Sp,3HS0O2S3y!sj$!#T@~!#T@YX!#=T~!#=T~!#=T3!$%}N!$GI1!s/%E!$GO+O1O1S3z!$'a%Q!$'>,{!#>bOw!#UN%|!#>bS!$&}&3z!$&}'}!#3v&x!#U`8!z2-1O2S3~!sz$!#?&~!#?&MX!#Un$40!#?&/23O2S41!#Un%22O2S42!#Un8X!#?&<X!#Un0X!#Un0!s5+QQ1]!s5-TQ1\!s5-VQ1[!s5'ZQ1XQ1KQ1Z!s8&!#:q~!#:q~!z@$=Q!#54'!#VCMWO2S43Q43!#:s-1S!#?V~!#?VQXQ1X!#?V~!#?V~!#?V$|!#:/,w!#VB$44!#?dQ43!#VB'43!#TI$45!wz~!wz`40!~k&!tv%6!#?y,!#@#0X!#VG%41Q42!#@#~!#@#~!#@#_24O2O3S47!#@#[24O2S48!#Pi2!#?q~!#?qS!#VG,25!#?q~!#?q~!#?q3!#>cO47!#VG$49!#VGT!#>Q&48!#VG:!#>C~!#>CR25!#VG$4:!#>C06O2S4;!#VG%21O2S4<!#VG7!y9,!#>C3!t&$!#>C+!s5,LQ1^!s5-QQ1]!s5-TQ1\!s5-VQ1[!s5'!#>C,!s8%!#>C~!#>C~!#>C%!#3P'!#9PG43!#>F$!#3K$=!#>C~!#>Ca25!#>C~!#>C~!wc$!~U%!#>5T=!~P%!#>&~!#>&a:Q!#=w<!~i%3eQ4;Q4<O6O9Q1;Q!$yn&g01>B!$mM%!#LB$2I0!$xW%pQ1yf4f3f2f1O;O3ei2E1H!v=$Ei2F4bits!s4$Fi2G4hold!s4$Gi2H4fout!s4$Hi2I3fi!$Vg$Ii2J1m!s1$Jo").
Qed.
Lemma exit_grows : forall m fin fout hold bits x, m x <> None -> (EXM m fin fout hold bits) x <> None.
Proof. intros m fin fout hold bits x H. unfold exit_mem6p. repeat apply wbytes_grows. exact H. Qed.
Lemma exit_msg : forall m fin fout hold bits v, cell DPImg.psegs m (ZP + 48) 8 v -> cell DPImg.psegs (EXM m fin fout hold bits) (ZP + 48) 8 v.
Proof. ltac2:(KReplay.run1z (kr_t_If6_runp ()) [] "#$]Lp%1p%2p%3p%4p'2g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15!s2%6O1S17O1S18O1g003LQ10Q11Q!sG'9O1pB1000g005bS1:Q!s%-g01RJS1;g007OS1<f5g00D6S1=p,2ZPg00E3S1>!tY21:S1?Q!t\'@!s,%AO1S1BO1S1CO2S1Dg00LOS1EQ!s%7g00LnO1!s$%S1F!s1,Gf0O5g01SmS1HQ1<g00I@S1IQ!s%-f6g00JHS1J!tt$!un$KRS1KQ1GQ!u1$I0g018ZS1Lf5g0197f2Q1>!v2$S1MO2O2S1NO2S1OO2S1PO3S1QQ1J!sc%ZPQ1MO2S1RO1Q1KQ1Fg019TS1SQ1=!sm$?!v%$!uv$O1Q1Lg01:kg00<ep,1sp,1cp,1rO3S1TO1S1UQ1NO2O2O1S1VO2S1WO3S1X!t?0>Q!v`%YO2S1Z!tG&!uD&P0f4O2S1[O2S1\O3S1]!sb3!xu$^O2S1_!u''Q!t~37!t~/<GQ!tk%`f4!tj'aO2S1bO3S1c!t-'1SQ!xm&B!wf%dO2S1e!tn'g01=bS1ff3g00dhS1g!sU'!y3&hQ1ff2!vn&i!w?%jO2S1kO3Q1DQ1Gf1!t72!s%%?Q!yo%!y-'lO2S1m!uP'iO2S1nQ!y8$Q1c!sp,eQ1k!s=']!s=,_Q1b!s='X!s=,ZQ1\!s='Q!s=,RQ1W!s=%f6!s<'!w1&Pf0g00bCS1oQ1hg00bkS1pp,1sO1O2S1qg00dLS1rg00CXS1sQ1hO2S1tg00C<S1uQ1sQ!sW,Q1r!s7$gQ1h!s=-S1vO2!}l%S1w!s/'xQ!se&!sx$yg00eES1zg00eaS1{!si/f1O3pB0000i202HapB0120S1|Q1yQ1z!so'!t4+pB1!sF$}Q!uN$!yK'!s%/!x?&~!s,$20O1S2!s0$2O2S23Q1t!s{&22!uM2!sH%4!uG+25!s/'6!t\'!u2$22!u+,!t~&27!t~0!sk,!t~&28!t~'^O2S29!tT,1^!v{3!sH$:!tT,;!s/'<!tT01^!tT5=!tT1:!tT3>Q!x|'fES2?!x4+2@!v5-?!xb8!sT/A!tk,B!s/'C!vA1?!xM3!tq'D!tq1A!tq3E!xG-7O1S2FO2S2G!tn-F!th3!sH$H!tb,I!s/'J!tb1F!t\5K!t\1H!t\3L!t\,!y`%MO2S2N!t\-M!t\3!sH$O!t\,P!s/'Q!t\1M!t\5R!t\1O!t\3S!x,+gcS2T!wW,U!t_-T!x,9!sT-V!tk,W!s/'X!tk1T!x,;Y!tq1V!tq3Zf1g00]4S2[g00iEg00ikQ!~j&O2Q1teS2\O1S2]Q2Wf4Q!s3%^Q2Pf7!s3&_Q2If:!s3&`Q2Bf=!s3&aQ2;f@!s3&bQ25fC!s3&cQ1wQ1:g00PIS2dg00PiS2eO1g00QUS2fQ!s3&RSS2gQ1:f!v%$hg00SOS2iQ1:!sE$SmS2jg00TQS2k!s;'U<S2lg00U[S2mQ2mg00V;S2ng00W?S2oQ!sQ&Q2lQ!sG$Q!sB%cS2p!tc%YTS2qQ1:Q1sO2S2rg00jLS2sg00Y1S2t!sA$3O2S2uO4g00Z^S2vO7S2wg00[>S2xQ2mO1Q!t:9Q!t5$Q!s}$Z7S2yg00XNS2z!s<$uQ!tI&CO2O3S2{O4Q2vO7O8g00[`!sw,nO2S2|g00\Bf0f2Q!x1$]NS2}g00]nS2~O2g00^NQ!s8$^hf0f2O2Q2~O3dg00_T!uX%f1O3O4S30i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!z&$4!sr$rQ1sf0O2S31!#6-&=f1!uA$S32!z;04f0p,2ZPp,4HZP!sZ$3i257__arith!t1$5i267__sat78!s7$6i27!s7&6!s7$7i28!s7&4!s7$8i29!s7&2!s7$9i2:!s7&0!s7$:i2;!s7%6!s{%;i2<!s7&!s{%<i2=!s7&5!s7$=!s='>!s=&7!s7$>!se'?!s=&9!s7$?!t5'@!tF&1!s7$@!t]'A!s=&3!s7$A!u,'B!s=&!tA%B!s+$7i2C!s=&!tA%C!s+$6S34Q1qQ1xQ1|Q1}Q23Q26Q27Q28Q29Q2<Q2=Q2>Q2@Q2CQ2DQ2EQ2GQ2JQ2KQ2LQ2NQ2QQ2RQ2SQ2UQ2XQ2YQ2ZQ!~D$Q!~=$Q!~6$Q!~/$Q!~$$Q!}y$Q!}r'Q2d!}[$Q!}c&Q2hQ!}O&Q2j!{^9!{u@!{e2!#J;/Q!#>^$O1O1S35O1S36!|+$37Q!}L$k3S38!sf$!sc%hO2S39Q11Q21O1O3S3:!|U&S3;Q!}UI!t^%{!sy'MO2S3<O3S3=Q2yQ!t=%39Q18O3S3>!}\+Q2|Q3!z%%!xg%!zF%3!|51=f0Q36O2S3?Q24O2S3@!|@$=Q3!#FT%3A!#;#2!|A11O2S3!y=%!yI%!{x&!yf%!z'%!s+$:!s+$;!s+$<!s+$=!s2->!sD-?!sV-@!sh-A!sz-!zW&!s+$!zL&!u/&1Dg00DSS3CQ1GO1S3DO2S3E!u<$eS3F!zp~!zp}w!yCJrQ2yQ2u!xtN!#5y&f1!xS1Q3!~w%!xC~!xCGg00NdS3Gg00@QS3HQ1GQ3H!xY%!#Kz$3Cf0O!zD$I!xR$i2D1n!uV$D!xY~!xY|!~vRuQ!~k%J!~k$!~]O!~H'f1!~G&K!~G4Q!~7~!~7T!x\&!~+$L!~+%g00`MS3MQ19Q1PO2S3Ng00`mS3OQ1GQ1OO2S3PO6Q3!yK%GQ3Hg00`3S3QQ1uQ3E!#YW$2S3R!s6$IQ1DO2O2!yU'!x/?g00V[S3S!#9YT!#7`$!}\+!sSB!xH$!#B]+7!xHFQ!#5a&=f0!#A+%T!xS&Uf0O2!xg&0!s:&VQ3T!ul%!#8+,O!t'%5Q3QQ!v<&L!v<&S3WeQ!s&$NQ3PO6O=Q34Q!#6X~!#6X~!#6XN3J!#6XUQ3K!#6Y~!#6Y[!{|'F!#6O'Q1R!#6M,X!~n&!#6H~!#6H~!#6HP3J!#Cx,4O1S3YO2S3ZO3S3[!#6[[Q3KQ3YO2!#6Y~!#6Yd!xf%Q1FO1S3\O2S3]!#6_$Q!#6Z%WO2S3^Q3OQ1FQ1VO2S3_O!yW1!#6P&Q1RO2S3`!s4$X!#6NMQ!#6I\!}M+!sSB[!#6IY3UQ3V!#65&Q3V!xA%!#63B!uy%]!#63'aeQ!s&$^Q3_!#63~!#63~!#63V!#Mh2Y!#MI$b!#6IV!#@=$!}P$c!#6S~!#6Sc!#E|+Q1Z!#6S,d!#6S~!#6S~!#6SXb!#Eu%e!#6@]cQ1M!#6@~!#6@hZ!#Eq%f!#680\O2S3gQ!#Eg%[O2S3h!#Eg0!#68,ZO2S3i!s4$d!#68~!#68,b!#68He!#68\!#E?$!}i$j!#6B+j!xC%!#6BB!v'%f!#6B'keQ!s&$gQ3h!#6B~!#6B~!#6Bf^!#6B$l!#6B\^O2S3m!#Eo~!#Eoo_!#6B,n!#6B~!#6B~!#6BXlQ!#E\$o!#6B]m!#E\~!#E\k_Q!#ET$p!#6B0bO2S3q!#ET&aO2S3r!#ET;_O2S3s!s4$n!#6B~!#6B,l!#6BHo!#6Bb!}i$t!#6B+t!#E^H!v'%p!#6B'ueQ!s&$qQ3r!#6B~!#6B~!#6BfdO2S3vO3S3w!#6E\!sk$xO!#j>31Sp,3HS0O2S3y!wS%!{R%!{d-!#Eo~!#EoGe!#6S,z!#6S~!#6S~!#6S%!#d[H!#r35!$8K$2Q35!$6N+!#r?${O2S3|O3Q2sQ!#qo,}!#7dOwQ3<O3!#7aS!#qS'{O2!#qP%~!~V'x!#G78!z5-1O2S4!t-%!#8%~!#8%Me!#GE$41!#8%0kO2S42!#GE&jO2S43!#GE;eO2S44!s4$z!#8%3!yK5g00R5!s>$gQ1:f2O2f1g00S1!wx$O4S45!#=@C!#8cV7Q2yQ!$&{%!$>$%2S46!#8sG!yK%46Q!z6%!#r&-7S47!z8+!#hE]!t0+vO3S48!teO8!{2+!#:e,!{4Ci2E4__x!wq%E!wq&!xC&?f1!#h\'1!{R$f0O2O2S49!sI'AQ1=f2!#6g$4:!#;C'4!#{Q$Q32O!$'W1!s+$E!{s'2ZPp,5Hd_ZSO3S4!{2%5Q3QQ!y`%41!#;^&4<eQ!s&$2Q43!#;^~!#;^~!#;^flO2S4=O3S4>!#;^\!sk$?!#ED2!#;P~!#;PS!#J}-m!#;P+4@!#J}~!#J}~!#J}&!#:?O4>Q3Z!#:?U!#:,'4?!#Jz9!#9w~!#9wTm!#Jz$4A!#9w0nO2S4B!#Jz&iO2S4C!#Jz;mO2S4DQ1uQ4@!#9wEQ!#9WD!#7yp!}l%E!#7yNE!xl+!#7yM!#7q/!#7Q4!~Z$F!#7Q+F!#Kn%!#7Q9Q!#7</!v}%A!#7<'GeQ!s&$BQ4CO6O=Q1;Q1<g01>Bf6!#8-%1Sp,2I0p,2P0Q1UQ1`f5f4f3f2O;!$QW&O5ei2F1H!u2$Fi2G1v!s1$Gi2H4bits!s4$Hi2I4hold!s4$Ii2J4fout!s4$Ji2K3fi!$,2$Ki2L1m!s1$Lo").
Qed.   (*     (         ): was `do 6 cwo` *)

(* [comment removed for export] *)
Lemma memi_msg : forall regs0 m0 ob v, MEMI (SAVED6p regs0 X) m0 ob -> cell DPImg.psegs mem (ZP + 48) 8 v -> cell DPImg.psegs m0 (ZP + 48) 8 v.
Proof.
  intros regs0 m0 ob v HM H.
  pose proof (FINV_agree _ m0 (MEMI_FINV _ m0 ob HM)) as Hag.
  apply (cell_agree_out DPImg.psegs (FF1 sp P0 ON) mem m0 _ _ _ Hag); [| lia | cbn; lia | exact H].
  unfold FF1. intros x Hx. cbn [in_franges]. clear - Hx Hd_spZ Hd_PZ HZP0 HZP1. unfold sep in *. lia.
Qed.

Theorem inflate_fast_correct : forall regs,
  getr regs 1 = ra -> getr regs 2 = zw (sp + 112) -> getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> 0 <= ir_out r < 2 ^ 32 ->
  cell DPImg.psegs mem (ZP + 48) 8 (msg6p_addr (ic_msg c)) ->
  ff_ok s c r = true ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_inflate_fast) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ getr R 2 = zw (sp + 112)
    /\ (forall k : reg, In k if_kept -> getr R k = getr regs k)
    /\ FPOST DPImg.psegs is6_LENFIX is6_DISTFIX msg6p_addr mem sp c r ZP S I0 P0 WB m' (inflate_fast (mkW s c r)).
Proof.
  intros regs H1 H2 H10 H11 Hir Hmsg Hok.
  pose proof (inflate_fast_run regs H1 H2 H10 H11 Hir Hok) as HR.
  rewrite inflate_fast_eq. destruct (ff_loop s c r) as [f mm].
  destruct HR as (R & m0 & Hms & C2 & Ckeep & Cg3 & Cg4 & HM0 & HFB & Hx).
  exists R. eexists. split; [exact Hms|].
  split; [exact C2|].
  split.
  { intros k Hk. unfold if_kept in Hk. cbn [In] in Hk.
    destruct Hk as [<-|[<-|Hk]]; [exact Cg3 | exact Cg4 |]. apply Ckeep. cbn [In].
    (*     (         ): Hk is the goal's disjunction word for word (if_kept = 3 :: 4 :: the kept list); tauto was 4.4 s u *)
    first [ exact Hk | tauto ]. }
  destruct HFB as (Bh & Bb & Bi & Bo).
  pose proof (Z.div_pos (f_bits f) 8 ltac:(lia) ltac:(lia)) as Hq0.
  pose proof (Z.mod_pos_bound (f_bits f) 8 ltac:(lia)) as Hm8.
  pose proof (Z.mod_pos_bound (f_hold f) (2 ^ (f_bits f mod 8)) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  rewrite ff_fin_eq by lia.
  pose proof (MEMI_out _ m0 (f_ob f) HM0) as Mout. pose proof (MEMI_len _ m0 (f_ob f) HM0) as Mlen.
  pose proof (MEMI_ob_b _ m0 (f_ob f) HM0) as Mbytes. pose proof (MEMI_scalars C _ m0 (f_ob f) HM0) as Msc.
  pose proof (MEMI_FINV _ m0 (f_ob f) HM0) as MF.
  pose proof (FINV_agree _ m0 MF) as Mag. pose proof (FINV_grows _ m0 MF) as Mgr.
  pose proof (memi_msg regs m0 (f_ob f) _ HM0 Hmsg) as Mmsg.
  destruct (exit_zs (xmem m0 mm) (f_in f - 0 + 0) (f_out f) (f_hold f) (f_bits f) ltac:(lia) ltac:(lia) ltac:(lia)) as (Z0 & Z8 & Z24 & Z32).
  replace (f_in f - 0 + 0) with (f_in f) in Z0, Z8, Z24, Z32 by lia.
  unfold FPOST, ff_post.
  assert (COMMON :
    arr_len (f_ob f) = ON /\ (forall i, 0 <= i < ON -> 0 <= arr_get (f_ob f) i < 256)
    /\ cells DPImg.psegs (EXM (xmem m0 mm) (f_in f) (f_out f) (f_hold f) (f_bits f)) P0 1 1 ON (arr_get (f_ob f))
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem inflate_fast_spec6p_ok :
  (forall mem sp ra s c r ZP S I0 P0 WB, iff_pre DPImg.psegs is6_LENFIX is6_DISTFIX ROD6P_LO ROD6P_HI IMG6P_TOP mem sp ra s c r ZP S I0 P0 WB ->
     wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x2fc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x314)) : word)
     /\ wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3bc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word)
     /\ wleg_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) ((waddr! (AddrP.f_inflate_fast + 0x410)) : word)
     /\ wleg2_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem)
     /\ w3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem)
     /\ w3c00_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem)
     /\ do3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem)) ->
  inflate_fast_spec6p.
Proof.
  intros PART5. unfold inflate_fast_spec6p, inflate_fast_spec_at, A6P_INFLATE_FAST.
  intros mem sp ra s c r ZP S I0 P0 WB regs C Hmsg Hir H1 H2 H10 H11 Hok.
  destruct (PART5 mem sp ra s c r ZP S I0 P0 WB C) as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  symex_pc_lit. change (seg_rom DPImg.psegs) with s6p_rom.
  exact (inflate_fast_correct C P1 P2 P3 P4 P5 P6 P7 regs H1 H2 H10 H11 Hir Hmsg Hok).
Qed.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
