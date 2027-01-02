(*         (ZIB_P P-IFW): inflate_fast's window-copy legs in inflateBack's mode on P.  The window IS the output buffer
   (WB = P0), so a window byte FWin i is read at P0 + i from the LIVE output cells, and the model is InfBack's cp1_bk.
   J6P/If6_5p's wleg (three heads) / wleg2 / w3 / w3c00 walks with the reads swapped, as           's J6B/IfBk5 does
   for U's If6_5: the trips are the same machine code, each one load before its store, so each read is a byte of the
   current output array.  The legs that read no window (w3_head, w3c_head, w3_tc0c, w3_td8_*, do3) stay Ifw5p's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p If6_5Ip If6_5p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6BP Require Import IfwCtxp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import Ifw1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import Ifw5p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IfBk5p () := KReplay.lz_vm "#$U%I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>3na!t'$5stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u8G1!tnW4D17b3J6P6If6_1p7KREGS6pC9!srU3J6S:InffastCtx6ffx_of!vTg<InflateState:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addr!u}{code!u}|!t'$!xxfMEMINV!z^\2DP5DPImg5psegs!}>n7arr_len!v`t9ic_outbuf!#3^15Logic2eq00C8!tCVPropExec4getrK!#6=C1!#6==Z!#5p-!tk-4True01!xgW2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!v983and00!s^<2le!sB>t!t>=pow!v&@1C<!z]Z4J6BP6IfBk5p3FXG4Walk;src_read_bkK!xq;1!y3:x!y3b3rdnK!#<h?2!sEA1K!#;TB1!#:]:?!s<26BvBase=bytes_le_to_Z!}ysget!zmW!x$$7IfwCtxp9MEMI_ob_bI!wBV6CatSim6msteps!~;cmkst!#=e\D6P6Segs6p7s6p_rom!#CK<bool!|}>3eqb!uAW7CatExec6w!xf$!yCSZ_to_le_!sc%!tk<sub!#4TY9!#4T$Tac6reg_i!|==!#G,$2!sFB!|?=!w$%2!z]d:!z]$map_PC!#8E?;bv_unsignedC!#6`7not!~>D2!}Yg;!#;Y%Fast6x_la!{<Y!s}?5x_end!s|vbeg!s|s7x_wsize!s~whav!s~xnex!#<C<4lxor!#>fd5zaluwK!#L~?5Instr5aluop03!#=`?3!#9Tm6wrap32!ux<8eqb_spec!#6`;7reflect!#R$-5Lists7ListDef6Forall02I!vhY6!vh%8sidecond00C!sobc_denot!#6Zc3mkEC!#?O;app!#7ddNoVals!snd2F0!udeF0'K!x1j5K!|dd4expr03!sok2!uQk1!~GG;branch_!sX$2!u:k;!sok<!sok1!#=878eq_ind_r!#3~;7add_0_!#6{e2ed!t4<6modulo!sF<>pow_pos_nonneg!#L<7!#P\$!#E8<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!u[$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#HJ<uni!t\?4ki!|=%!t|D4K!t|L!su77EnvRing5PE!~H%!stC3Op2!spG!#G<=!ur$!uRG5!t\I3!sqF3!u$E3!x;<8B!sm&!sH6!zd-CZ!sT$Checker_sound!#J:A1!sxA=!sx0!sR6!{@&4fin!~%=9mod_small!vnI5!vJE7!#4'd6szwrap!#@>]Aux>!sk%32!uV'!#BE@1!#AT`9scs!#AUi=!t`%_of_rev!#[l73and!u$\!t8,7pins_okI!#:Ui0!{9=pro!#4c8!#7q:!#3uD5Psatz06!sOK2!tLN!tx7!#8y+3!sD@!#dQfvv!xKd8vb_go!#G+f8f!spk7rg!sp$!#LA`6region00K!smh!~Xb7flat_ok!#L@<snd!t1a6sok!t0@fst!#_2J>Riscv!sE+8store_ok!#Ct<to_na!#5,d>symex_!t>+!|Q5;ZifyClasses;rew_iff_rev!#Do2Peano2le!#BB7!sk/5mkrel!uP=of!uP$!sF24Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#IT8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`E!#T>f8!~V&!#3Hd;!y\&ou!#`mX!$$h05p4cfg5!tdd4RVal!#4<`9sym_state01!#5uasentry!#5uc!sm&!t\b!uN-!#\oa3run!yVe!uK$!t_%!#6N;6length!$42=N00!#k5@5bv_eq!#9Paregs_ok!#93b_reg!#=Rechanged!soesr_pins!uMa5sr_i!#<Fbinv!v~d4s_pc!sia9mem!#J[_!v2+_log!#9T76!#\&$!zsA4BvWf!$#}9x!$8Xh=!$8X$P_frame!#]};tra!y7c6s!#~?$3!uh%7tactics<f_equal_help!#R+D4!{Ud:!#y@$_sub!#W3E7!#^l75False00!$,cp=wtrip_bk_stm!$#?\!t&$5Ifw5p7x24!#vwj!$5O/8is!#s{$!#OSJ4!xI>3Pol01I!#umrfromptr!#;,X3J6B9IfBkModel4fidxC;!x[j7srcb!#5>Y!tf18cblit_bk!tjl9!tj$!ue$!tlYS<!$>P%!to$6fr_ad!#i1=eq_d!#w=36Specif7sum!$-w%!tZV!$&u/8MEMI_cp!#62`9InflRod6p8ROD6P_LO!svqHI!sveCtx6p9IMG6P_TOP!$7&rset!syn4parr!$%Gr9from_succ!|pe9fidx!sr\!#{K2DirsC!$9m\<!$9m$!#<|$".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* a copy source in back mode: n bytes of the output array from fidx fr *)
Definition srcb_ok (ON fout : Z) (fr : fromptr) (n : Z) : Prop :=
  match fr with FWin i => 0 <= i /\ i + n <= ON | FOut i => 0 <= i < fout end.

Lemma srcb_fidx : forall ON fout fr n k, srcb_ok ON fout fr n -> 0 <= Z.of_nat k < n -> fout + n <= ON ->
  0 <= fidx (fr_add fr k) < ON.
Proof. intros ON fout [i|i] n k H Hk Hn; cbn in H; [rewrite fr_add_win | rewrite fr_add_out]; cbn; lia. Qed.
Lemma srcb_ok_adv : forall ON fout fr n k, srcb_ok ON fout fr n -> Z.of_nat k <= n ->
  srcb_ok ON (fout + Z.of_nat k) (fr_add fr k) (n - Z.of_nat k).
Proof. intros ON fout [i|i] n k H Hk; cbn in H; [rewrite fr_add_win | rewrite fr_add_out]; cbn; lia. Qed.
Lemma srcb_ok_le : forall ON fout fr n n', srcb_ok ON fout fr n -> n' <= n -> srcb_ok ON fout fr n'.
Proof. intros ON fout [i|i] n n' H Hn; cbn in *; lia. Qed.

Section Stmts.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 : Z}.
Context {LFX DFX : Z}.
Local Notation X := (ffx_of s c r).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation KR := (@KREGS6p sp ZP S I0 P0 P0 X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV DPImg.psegs mem sp (arr_len (ic_outbuf c)) ZP S P0).

(* If6_5Ip's leg statements at WB = P0 with the back-mode copies *)
Definition wleg_bk_stmt (hd ex : word) : Prop :=
  forall SV m f (n : nat) wi regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin wi ->
    getr regs 1 = zw (P0 + wi) -> getr regs 25 = zw (Z.of_nat n) -> getr regs 14 = zw (P0 + f_out f) ->
    (1 <= n)%nat -> Z.of_nat n < 2 ^ 17 -> 0 <= wi -> wi + Z.of_nat n <= ON -> x_beg X <= f_out f -> f_out f + Z.of_nat n <= ON ->
    let f' := cpn_bk X n f in
    exists R m', msteps DPImg.psegs (mkst regs hd m s6p_rom) (mkst R ex m' s6p_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 14 = zw (P0 + f_out f') /\ getr R 1 = zw (P0 + wi + Z.of_nat n)
     /\ (forall k, reg_in k [1; 14; 21; 25]%bv = false -> getr R k = getr regs k).

Definition wleg2_bk_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin 0 ->
    getr regs 7 = zw P0 -> getr regs 14 = zw (P0 + f_out f) ->
    1 <= x_wnext X -> x_wnext X <= ON -> x_beg X <= f_out f -> f_out f + x_wnext X <= ON ->
    let f' := cpn_bk X (Z.to_nat (x_wnext X)) f in
    exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x320)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x338)) : word) m' s6p_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 14 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [7; 14; 21; 25]%bv = false -> getr R k = getr regs k).

Definition w3_bk_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) ->
    getr regs 1 = zw (P0 + fidx (f_from f)) -> getr regs 14 = zw (P0 + f_out f) -> getr regs 26 = zw (f_len f) ->
    0 <= f_len f < 2 ^ 17 -> x_beg X <= f_out f -> f_out f + f_len f <= ON -> srcb_ok ON (f_out f) (f_from f) (f_len f) ->
    let f' := copy_tail_bk X (copy_while3_bk X f) in
    exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x418)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 14 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [1; 7; 14; 21; 25; 26]%bv = false -> getr R k = getr regs k)
     /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.

Definition w3c00_bk_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin 0 ->
    getr regs 14 = zw (P0 + f_out f) -> getr regs 26 = zw (f_len f) ->
    0 <= f_len f < 2 ^ 17 -> x_beg X <= f_out f -> f_out f + f_len f <= ON -> srcb_ok ON (f_out f) (f_from f) (f_len f) ->
    let f' := copy_tail_bk X (copy_while3_bk X f) in
    exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x478)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 14 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [1; 7; 14; 21; 25; 26]%bv = false -> getr R k = getr regs k)
     /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
End Stmts.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 : Z}.
Context {LFX DFX : Z}.
Variable C : iff_pre_w DPImg.psegs LFX DFX ROD6P_LO ROD6P_HI IMG6P_TOP mem sp ra s c r ZP S I0 P0 P0.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6p sp ZP S I0 P0 P0 X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV DPImg.psegs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrP.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 112 < 2 ^ 63 := proj2 (ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (ifp_ZP C).
Let HS0 : 0 < S := proj1 (ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (ifp_S C).
Let HI0 : 0 <= I0 := proj1 (ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (ifp_P0 C).
Let Hd_spZ := ifp_d_spZ C. Let Hd_spS := ifp_d_spS C. Let Hd_spI := ifp_d_spI C. Let Hd_spP := ifp_d_spP C.
Let Hd_PZ := ifp_d_PZ C. Let Hd_PS := ifp_d_PS C. Let Hd_PI := ifp_d_PI C.
Let Hd_ZS := ifp_d_ZS C. Let Hd_ZI := ifp_d_ZI C. Let Hd_SI := ifp_d_SI C.
Let Hmap_sp := ifp_map_sp C. Let Hmap_P := ifp_map_P C. Let Hmap_Z := ifp_map_Z C. Let Hmap_S := ifp_map_S C.
Let Hnin0 : 0 <= ic_next_in c := proj1 (proj1 (ifp_r_in C)). Let Hnin1 : ic_next_in c <= IN := proj2 (proj1 (ifp_r_in C)).
Let Hain0 : 0 <= ic_avail_in c := proj1 (proj2 (ifp_r_in C)). Let Hain1 : ic_avail_in c < 2 ^ 32 := proj2 (proj2 (ifp_r_in C)).
Let Hnout0 : 0 <= ic_next_out c := proj1 (ifp_r_out C). Let Haout0 : 0 <= ic_avail_out c := proj1 (proj2 (ifp_r_out C)).
Let Hroom : ic_next_out c + ic_avail_out c <= ON := proj2 (proj2 (ifp_r_out C)).
Let Hbeg0 : 0 <= ir_out r - ic_avail_out c := proj1 (ifp_r_start C). Let Hbeg1 : ir_out r - ic_avail_out c <= ic_next_out c := proj2 (ifp_r_start C).
Let HON : ON < 2 ^ 32 := ifp_r_room C.
Let Hwnext0 : 0 <= is_wnext s := proj1 (proj2 (proj2 (ifp_r_w C))). Let Hwnext1 : is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (ifp_r_w C))).
Let Hxbeg0 : 0 <= x_beg X := proj1 (ffx_beg_range C). Let Hxbeg1 : x_beg X <= ic_next_out c := proj2 (ffx_beg_range C).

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
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_PZ Hd_PS Hd_PI Hd_ZS Hd_ZI Hd_SI
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac kr_destr HK := destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).

(* a back-mode source byte: the live output byte *)
Lemma src_read_bk : forall SV m ob j a, MEMI SV m ob -> 0 <= j < ON -> a = P0 + j ->
  exists bs, rdn DPImg.psegs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = arr_get ob j.
Proof.
  intros SV m ob j a HM Hj ->.
  apply (bytes_read DPImg.psegs m P0 ON (arr_get ob) j (MEMI_out SV m ob HM) Hj (MEMI_ob_b SV m ob HM j Hj)).
Qed.

(* ---- wleg: op bytes from the window, one byte a trip (three loop heads) ---- *)
Definition wtrip_bk_stmt (hd ex : word) : Prop :=
  forall SV m ob w i k regs,
    KR regs -> MEMI SV m ob ->
    getr regs 1 = zw (P0 + w) -> getr regs 25 = zw k -> getr regs 14 = zw (P0 + i) ->
    1 <= k < 2 ^ 17 -> 0 <= w < ON -> 0 <= i < ON ->
    exists R, msteps DPImg.psegs (mkst regs hd m s6p_rom)
                (mkst R (if k =? 1 then ex else hd) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get ob w))) s6p_rom)
     /\ KR R /\ getr R 1 = zw (P0 + w + 1) /\ getr R 25 = zw (k - 1) /\ getr R 14 = zw (P0 + i + 1)
     /\ (forall q, reg_in q [1; 14; 21; 25]%bv = false -> getr R q = getr regs q).

Local Ltac wtrip_bk_tac R HR Hfr Hms :=
  let HK' := fresh "HK'" in
  intros SV m ob w i k regs HK HM H1 H25 H14 Hk Hw Hi;
  pose proof (src_read_bk SV m ob w (P0 + w) HM Hw eq_refl) as RD;
  pose proof (MEMI_ob_b SV m ob HM w Hw) as [Hv0 Hv1];
  pose proof (MEMI_map_P SV m ob HM) as WP;
  pose proof HK as HK'; kr_destr HK; clear_layout;
  destruct (Z.eqb_spec k 1) as [K1|K1];
  [ lazymatch goal with |- exists R, msteps _ ?st _ /\ _ =>
      symex DPImg.psegs cfg5 8%nat [false] [RVal (EVar 36%nat)]
        [(1, EAdd (EVar 32%nat) (EVar 33%nat)); (25, EVar 35%nat); (14, EAdd (EVar 34%nat) (EVar 37%nat))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 256); (37%nat, 2^32)] NoRegions
        [P0; w; P0; k; arr_get ob w; i] NoVals F0 F0' st R HR Hfr Hms end
  | lazymatch goal with |- exists R, msteps _ ?st _ /\ _ =>
      symex DPImg.psegs cfg5 8%nat [true] [RVal (EVar 36%nat)]
        [(1, EAdd (EVar 32%nat) (EVar 33%nat)); (25, EVar 35%nat); (14, EAdd (EVar 34%nat) (EVar 37%nat))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^17); (36%nat, 256); (37%nat, 2^32)] NoRegions
        [P0; w; P0; k; arr_get ob w; i] NoVals F0 F0' st R HR Hfr Hms end ];
  try side;
  lazymatch goal with
  | |- exists R, _ =>
      exists R; split; [exact Hms|];
      split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      let A := fresh "A" in
      split; [symex_reg HR (1%bv : reg) as A; rewrite A; f_equal; lia|];
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|];
      split; [symex_reg HR (14%bv : reg) as A; rewrite A; f_equal; lia|];
      fr_weak Hfr
  | |- _ => try brc
  end.

Lemma wtrip_bk_1fa84 : wtrip_bk_stmt ((waddr! (AddrP.f_inflate_fast + 0x2fc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x314)) : word).
Proof. ltac2:(KReplay.run1z (kr_t_IfBk5p ()) [] "#,B[p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1S1ApB1000g004ZQ12!s%%g005iQ!tK$6US1B!tB$!t:&CO1S1DQ1>O2S1Eg007:S1Fp,2spp,2ZPp,1Sp,2I0p,2P!s'%g008Fp,1sp,1cp,1rO3S1Gg009PS1Hp,1s!un$:lS1I!s4+<IS1Jp,3LFXp,3DFXp,1Sg00=W!sI%O4S1KQ!sI8?3!sI,Lf0O<S1Mg00@Pg00AZS1Np,3mem!u&$g00Bb!ui%D5p,1cO1O2S1O!uB/P0f7f6f5O:g00EPS1PQ!vs$EjS1Qf2g00FlS1RQ1Dg00GOS1S!vL$g00GmS1TO3S1UO2g00HIS1Vg00INS1W!t#%5O2O1O3Q!sz$Q1Qf3Q!sp$Q1SQ!w?&6!s/$!wE&XO1S1Y!s2%ZQ!t'%[O2Q1Vf4!so14!so-!si%!sl,\O1S1]O1S1^!sj&_!sj$Q!te'6!te%g00IkS1`g00JFS1aQ!uQ&f6!uF$JbS1bf6g00K>S1c!t9'!t3&d!u:'!zX$eO1S1fO2S1gO2O2Q1`Q1ag00K[S1hf9O2Q1bf9Q1OO2O2S1iQ1ig00L9f>f=f<f;!ti+;O2S1jf6f1g00MSS1k!zs$jO2O8g00MmS1lQ10Q!{F%mQ1m!t:$PQ1?Q1mO1S1ng00NGS1oQ1Nf>!um/<!}9&OHS1pg00OgS1qO1O4g00PFQ1mf0O2S1r!w-&2g00PhS1sf0!s]$QeS1tQ12f=f<O3S1uO3O2i202bspB0120!vT$S8Q!zA0!{|%!z,0?!ul$7f<f2O=!vI%Q1hQ1u!vE$Q1u!w1'6Q1<!w4%vO1S1w!vy,!sV$!t[$>f=O3S1x!sb&xQ1wO2Q1lQ1E!s%$`g00TCS1yQ1Ng00UGS1zp,2fxf<!yY$=!t;-B!yb-!s%26!sA-8O1S1{O1S1|O1S1}O1!s$;S1~!z@%20fAg00VIS21O5Q!tQ'0g00WUS22!}%%X5S23f=!zF'O2!tp7!t[+!s%2BQ!tX@24!tX&5Q20n010!s#$20!#5u$XRS26fA!yD/>O2S2!~G%YUS28Q1pQ1qO1!w>&@f?O3S29O2O3Q21O5O3!wa$M!zN'!}]$0Q1UO2S2:!t$%!t'+?O2!u\,!~8%!s\1[O2S2;Q1Vg00ZRS2<!v5/!sW7_O2S2=!t5&27!sS34Q1DO1S2>Q1PQ22g00ZoS2?!wH$\7S2@Q2>Q1UQ!s/&_!s/'!#4\1CO1S2AO1O1!vl$!sL'[g00\WS2BQ2>O1O3!s$%S2C!{y$]7S2DO3S2E!u$,2f1O2S2FQ1Qf>f1O2O3!#:J$i211qpB1121O2!s$'i221R!|s$2O2f0!{g&2!#3^$!wW&Af@O3!{d$g00]W!}<DDfCfBf<O;!t`$`Q1a!#:m&^cS2GQ1=!~m$2H!t3%2H!x''!#4t%!t6$_MS2I!uL$AfEf1!yD$_fS2JQ1@!v#$1!uL'31x!uL$3f>Q!#<@AQ1GQ!#<$&Q!#;{&Q1KQ1Lf?O<!xh0@!wi'd!{E&KO2Q1V!t-$!y=4!sS+SQ2A!x1&S2L!sX'ZP!sX?1Y!sX+M!sX&1S!sW@BQ1\O1S2N!s_+O!#9~,I0g00`HQ1G!zd%S2P!sr>:!sj+Q!#:j/g00a_!sj-R!sj>6Q!zy-S2S!so3c5!so-T!uOA]!so-U!so$g00dK!sg%1S2V!tVAN!se-W!se'ec!se+X!tL@2NO1S2YO1S2!#>d%2[!sk'g;!sk$S2!wA$]!sn>9!tP+^!xp'P0!x?@{!sX+!#?7&KO1S2`!ub@1{O1S2a!sa+b!sa&LO1S2c!saAB!#3x%d!vM-e!u`'hSS2fg00i1S2gg00j9S2hg00jeS2iQ17O1!|T+O3Q!s9&!xK%j!v}A!t=/k!t}%2fQ2gQ2h!sn'!}N+!t%3l!t%>|!s|+m!z:,1S!ud'!#;%-!s%2XO!#:v8!tA$n!vcAY!uD-o!tF'!{]-kCQ2<Q2\!sV$!#9%&!#:=/S2p!t1>C!t++q!vJ&!v-&1S2r!s^>X!s^+s!td&^O1S2tO3!uA<!}+/u!s[&dO1S2vO3!#8|+!s$;!#AL-Q1yQ1N!#?o'BQ20fGQ!#@'0Q22Q1>Q23fC!v+,Q!#?#5Q26fG!#>z-DO2S2wO1Q!#>u3FfE!ty$!#>r:!#>h3EO!#>h;2;!w4$<!tm/!sH2!#>O'w!sI22>Q!#<}'!#<t$D!#<t-!#<o2!#<j'?!wb,BQ!#9c?CQ!#9P?CQ!#9=>CQ2OO2Q!#8a3CQ2QO2Q!#853CQ2SO2Q!#7\3CQ2UO2Q!#753CQ2WO2Q!#6f3CQ2[O2Q!#663CQ!#5{?CQ2_O2Q!#5`3CQ2bO2Q!#5=3CQ2eO2Q!#463CQ2kO2Q!#3K3CQ2mO2Q!~H4CQ!~0$!}U4CQ!}B$!}54CQ!|z$!|r1CQ!|Z$!|RK!su-D!xQAD!xQ@D!xQ:D!xQ:D!xQ:D!xQ:D!xQ:D!xQ:D!xQAD!xQ:D!xQ:D!xQ:D!xQ:D!xQ:D!xQ:D!xQ:D!xQ7D!xQM!#5{=FQ20fK!#5{;G!#5{DK!#5{-HO2S2x!#5{6JfI!#5{PI!#5{EG!#5{Dx!#5{CH!#5{G0!w@,F!|1AG!|1@G!|1:G!|1:G!|1:G!|1:G!|1:G!|1:G!|1AG!|1:G!|1:G!|1:G!|1:G!|1:G!|1:G!|1:G!|17G!|1O!ss-H!x0@H!x0:H!x0:H!x0:H!x0:H!x0:H!x0:H!x0AH!x0:H!x0:H!x0:H!x0:H!x0:H!x0:H!x0:H!x07H!x0K!#59=JQ20fO!#59;K!#59DO!#59-LO2S2y!#596NfM!#59PM!#59EK!#59Dy!#59CL!#59RJ!{h@K!{h:K!{h:K!{h:K!{h:K!{h:K!{h:K!{hAK!{h:K!{h:K!{h:K!{h:K!{h:K!{h:K!{h:K!{h7K!{hM!sq-L!wh:L!wh:L!wh:L!wh:L!wh:L!wh:L!whAL!wh:L!wh:L!wh:L!wh:L!wh:L!wh:L!wh:L!wh7L!whI!#4P=NQ20fS!#4P;O!#4PDS!#4P-PO2S2z!#4P6RfQ!#4PPQ!#4PEO!#4PDz!#4PCP!#4PRN!{H:O!{H:O!{H:O!{H:O!{H:O!{H:O!{HAO!{H:O!{H:O!{H:O!{H:O!{H:O!{H:O!{H:O!{H7O!{HK!so-P!wN:P!wN:P!wN:P!wN:P!wN:P!wNAP!wN:P!wN:P!wN:P!wN:P!wN:P!wN:P!wN:P!wN7P!wNG!#3n=RQ20fW!#3n;S!#3nDW!#3n-TO2S2{!#3n6VfU!#3nPU!#3nES!#3nD{!#3nCT!#3nRR!{-:S!{-:S!{-:S!{-:S!{-:S!{-AS!{-:S!{-:S!{-:S!{-:S!{-:S!{-:S!{-:S!{-7S!{-I!sm-T!w4:T!w4:T!w4:T!w4:T!w4AT!w4:T!w4:T!w4:T!w4:T!w4:T!w4:T!w4:T!w47T!w4E!#3:=VQ20f[!#3:;W!#3:D[!#3:-XO2S2|!#3:6ZfY!#3:PY!#3:EW!#3:D|!#3:CX!#3:RV!zl:W!zl:W!zl:W!zl:W!zlAW!zl:W!zl:W!zl:W!zl:W!zl:W!zl:W!zl:W!zl7W!zlG!sk-X!vr:X!vr:X!vr:X!vrAX!vr:X!vr:X!vr:X!vr:X!vr:X!vr:X!vr:X!vr7X!vrC!~^>ZQ20f_!~^<[!~^E_!~^/\O2S2}!~^7^f]!~^Q]!~^F[!~^E}!~^D\!~^SZ!zR:[!zR:[!zR:[!zRA[!zR:[!zR:[!zR:[!zR:[!zR:[!zR:[!zR:[!zR7[!zRE!si-\!vX:\!vX:\!vXA\!vX:\!vX:\!vX:\!vX:\!vX:\!vX:\!vX:\!vX7\!vXA!~&>^Q20fc!~&<_!~&Ec!~&/`O2S2~!~&7bfa!~&Qa!~&F_!~&E~!~&D`!~&S^!z8:_!z8:_!z8A_!z8:_!z8:_!z8:_!z8:_!z8:_!z8:_!z8:_!z87_!z8C!sg-`!v>:`!v>A`!v>:`!v>:`!v>:`!v>:`!v>:`!v>:`!v>:`!v>7`!v>?!}N>bQ20fg!}N<c!}NEg!}N/dO2S30!}N7ffe!}NQe!}NFc!}ND30!}NDd!}NSb!yv:c!yvAc!yv:c!yv:c!yv:c!yv:c!yv:c!yv:c!yv:c!yv7c!yvA!se-d!u|Ad!u|:d!u|:d!u|:d!u|:d!u|:d!u|:d!u|:d!u|7d!u|=!|r>fQ20fk!|r<g!|rEk!|r/hO2S31!|r7jfi!|rQi!|rFg!|rE1!|rDh!|rSf!y\Ag!y\:g!y\:g!y\:g!y\:g!y\:g!y\:g!y\:g!y\7g!y\?!sc-h!u[:h!u[:h!u[:h!u[:h!u[:h!u[:h!u[:h!u[7h!u[;!|7>jQ20fo!|7<k!|7Eo!|7/lO2S32!|77nfm!|7Qm!|7Fk!|7E2!|7Dl!|7Sj!y;:k!y;:k!y;:k!y;:k!y;:k!y;:k!y;:k!y;7k!y;=!sa-l!uA:l!uA:l!uA:l!uA:l!uA:l!uA:l!uA7l!uA9!{T>nQ20fs!{T<o!{TEs!{T/pO2S33!{T7rfq!{TQq!{TFo!{TE3!{TDp!{TSn!xy:o!xy:o!xy:o!xy:o!xy:o!xy:o!xy7o!xy;!s_-p!u#:p!u#:p!u#:p!u#:p!u#:p!u#7p!u#7!zx>rQ20fw!zx<s!zxEw!zx/tO2S34!zx7vfu!zxQu!zxFs!zxE4!zxDt!zxSr!x_:s!x_:s!x_:s!x_:s!x_:s!x_7s!x_9!s]-t!te:t!te:t!te:t!te:t!te7t!te5!zD>vQ20f{!zD<w!zDE{!zD/xO2S35!zD7zfy!zDQy!zDFw!zDE5!zDDx!zDSv!xE:w!xE:w!xE:w!xE:w!xE7w!xE7!s[-x!tK:x!tK:x!tK:x!tK7x!tK3!yh>zQ20p+01@!yk<{!ykD!sf%!yn-|O2S36!yn7~f}!ynQ}!ynF{!ynE6!ynD|!ynSz!x1:{!x1:{!x1:{!x17{!x15!sY-|!t1:|!t1:|!t17|!t11!y:>~!y:&D!y:;!xo&!y=FD!y=-p+01AO2S37!y@6p+01Cp+01B!yFP!sX%!yID!u#2!yL;7!yLC!u9$!yOS~!x+9!}<&!x/7!sA&!x24!s>&!x51!s]1A!sx=A!sx:A!sx/!y,=!wh$!y0&H!y0?D!y0HH!y02EO2S38!y0:Gp+01F!y0TF!y0ID!y0E8!y0GE!y0R!vp&!wv;D!wv:!$h%/!s[3E!s[:E!s[,!xQAG!xQ&L!xQ?H!xQHL!xQ2IO2S39!xQ:Kp+01J!xQTJ!xQIH!xQE9!xQGI!xQVG!wY:!$^|,g00lU!uE$!tS,g00m7S3:!sZ$2!sC13!wN&!sU-O2!s:&!$^p/2Q!sg/L!sg-!xs@N!xs&!$RT8f!xc?S!xc2PO2S3;!xc:Rp+01QO3S3<!xfRQO2S3=!xiG!$R_D3;!xiG!$RbH1!w4,M!w4,S3>g00mZS3?g00n;S3@g00oDS3AQ1N!v$$g010KS3B!s`$g011PS3CQ12Q2@Q12!un$!s1&+01P!s<8N!s1%!v},!u-%O3!sI,OQ2BQ1!u\$!s$,g011mS3D!s0$35S3Eg0149S3FO4S3GO3S3Hg015>g016GS3Ig017PS3J!x?$!s%~!yD$O1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1Q!u{%3iO1S3jO1O2S3kQ1h!u3'Q!vC/3jO1S3lO1S3mO1S3nO1S3oO4S3pQ2@Q3@g018YS3qQ2Dg019bS3rg01:T!y_$<O1S3sg01;]!s6$;O1S3tQ3IQ3JQ!sw%ug01<fS3v!%2/+O2O2S3wO2S3xQ3vQ1hO1O4S3yQ2BQ3@!z[%zg01=oS3{Q12!{t$!#>E$!%Nj-nQ1o!zi&TQ1Vf1O1!wg+4Q!%N@+Q!%N;$!zB,S!{D$O3S3|O3!|7&0O2i241z!s3$4p!#<q$!}>%hO2g01>MS3}Q3;O1O6!tY?!#3s%g01>nS3~Q!|M%NQ!|H=Q!s<8O!|H&3<!|r0!|95Q3DO3Q3EQ!|&$40Q3kO2!u+$!v-B3~Q40Q3oO2!u|/eQ!~_,Q3GQ3pO4eS41Q3?Q3@Q3HQ!wo,Q!we%1W!~I&!%:a&S4!%[l$!%R^$1@3S43f0Q1cQ1dQ3sO2S44!tr%3S45!w9%!sr&!s`-f0!sH&6!sH%g01@SS47Q!%V5'2YO1S48O1S49O2S4:Q1b!{P$dO2S4;!%IX%4!%IX&h!tP&!sS%<O2!#67'000S4=!%Rq&!sd$>g01A;S4?g01AWS4@!s`%f1O3pB0000i252Ha!ti$5S4AQ4>Q4?!tA'!t'/!sF$BQ!u/%3tO2S4CQ!tl+3t!tl2!sH%D!tl3E!t/&!tW%3t!tW,!tQ'F!tQ1D!tQ3G!tQ&1fO2S4H!tQ,1f!tQ,g!tF3I!tF01f!tF5J!tF0!sh0!sF$K!tF&2ZO2S4L!tF,2Z!uq2!sH%M!tQ3N!tQ02Z!tQ5O!uq1M!tQ3Pp-0!}5$Bg01B;S4QO1Q10Q4QO1g01BgS4RQ1!%P]$4Sg01CES4T!|y$g01CcS4Ug01DGS4V!s;'E2S4Wg01EQS4XQ4Xg01F1S4Yg01FQS4ZQ!sQ&Q4WQ!sG$Q!sB$G5S4[!{}%G`S4\!{T$7O2S4]g01HCS4^g01HjS4_!sA$!#>C&S4`O4g01IMS4aO7S4bQ2JQ4XO1Q4U!t::ImS4c!sB7Q!tm9Q!th$Q4`g01JQS4dQ4]O4Q!t>%eg01K8S4f!s`7f3O6S4gO7S4h!tf,!t3>g01K\S4i!t>$]Q!uc%!%G%+3S4jQ4^!s>&1hO2S4k!tY+lO8O8g01L?!t/,YO2S4mg01Laf0f2Q1kQ22g01MSS4nO2S4oQ!%WZ%1N3f0f2O2Q4nO3dg01N!t4&f1O3O4S4pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zL$9i2:4__p!s4%:!z7&!#5#'!#B]'4qQ1!%_k$!s9%f1O2f2O2S4r!#7M&Wf!v2-!#5b%s!|%/!{E$9!s+$:f0Q1bp+01W!}9%+01Wf9!#BL$4S4ti2;7__arith!u+$;i2<7__sat32!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$CQ43Q42Q44O2S4ug01O>!s6%Q4:Q4=Q4AQ4BQ4CQ4EQ4FQ4GQ4HQ4IQ4JQ!#3a'!#9J$v!#6T,s!#3a'44!#3V2w!#6I0s!#3V4x!#3V04!#3V2yQ4LQ4NQ4OQ4!wr$2BQ!#3Z-Q4SQ!#3F%!}U:Q!}P;e!}SB]g01OaS4zg01PHS4!#;|$!{$%dO2S4|Q15Q1eO!{3$!|@&}O7S4~!}P,!~tWkQ4dQ4j!sz&!sSBjQ4zQ!tj&|Q1=O3S50!sa&O7O8Q4mQ4!|\%!yP%!yE%8!|Q%!uC$!|'00O2S51Q1bf0!{E$S52O2S53!sM'hQ1Wf1!#?h,54!xo%54!x,$!x/09f0p+01Y!#D5$!{d%;!{j%!{_%!{T%!{I%!{>%!{3%!{$%!zu%i2D!{-%40!s7$Di2E!s7&1!s7$EO3S55O6g01PkS56Q3tQ4!u+$7g01R4S58!{N$!{KG!z'd!xjb!#7E'6!s%gv!%W&4S59!s;5!sE/:O1S5;O2!zCU!#<6&!si%<O2!zELS5=Q12Q!y|+5;Q!ym-!sq$!ym0S5>!yp%W!#6u$!ypZO2S5?O6!#8T%3~Q3GQ3xO!s1+!#MH%2O3S5@!#H}3yO4eg01SA!#H|$O2S5AO6!zE$SbS5B!sS/2@!sK$pQ3zO3O4S5CeQ5Cg01TjS5D!sB$!t''SQ40O3S5E!s['y!sd,!#Nu+5FO3S5Gf0O4Q!t9+SQ40Q5GO4S5HeQ5Hg01V9S5!%ih$!#\h&O!%oJ$5J!#ZJ1R!#Xq2!sU+[O2S5KQ1V!w3%!tM$L!sN6_O2S5MQ1VQ3=!sL%NQ4?O2S5O!#;m$LQ5IQ5LQ5Op+01K!s4$NQ4?p!#]d$TO4O4O4!t$,!tr%!#OA'O!#OA=RQ!#Xy=Q3|!#Ok/!#OAB5PQ3k!v,3!ux$Q3~Q5PQ3u!sD4M!sD-!#TD$l!#Ux+nO1S5Q!#6,$!w-'4?!#\+$S5SeQ5Seg01VTQ5Pp!#QI'1!#CE$W]S5TO2S5Ug01XfS5V!|:$T!#7Y&Q3kO4Q2@Q5UQ!sB,ZQ3u!s=6^Q5RO4Q2BQ5U!uy'S5WO3S5XeS5YQ5XQ5I!#8;'!vn$O2S5ZQ1b!v{%4<O2S5!y&$\!sN$!sQ'+01SO2S5]!#AU%S!sQ&^O2S5_Q1`Q!sW5QO2S5`!sW&Q!#9g%aO2S5b!sQ/!#VP+T!t5%3S5cO2S5dQ1bQ5cQ1wO2S5eO2S5f!t23RO2S5g!t2&RQ4DO2S5hO2S5i!z]&jO2S5kO2S5lO2S5mO2S5n!z\$ZQ5[!#9/~!#9/,!#>QBz!#JB,5o!#IrG!#?1&!s^,p!#>OGbQ1hf0O2!vb%f!zu$q!#=m1,2P0p,3HP0!#6|ZS5r!vyW!s%%2@Q4Qg01YFS5sg01Z2S5t!|>%Z[S5u!~T$LO2S5vQ!s?$Q!s:&KO2S5w!s:0!#ZY&!s6+qO2S5xO3S5yO3S5zO3g01[DS5{O!xI+O3S5|!#R8,\0S5}!tO%\NS5~!wY$f1Q!s;$!s+0!#R_$3O2S60f3Q!sQ&O4S61!s512f3!sS&2O2S63O4O4!#FkZ!y<F!#S$$eO2S64!#>5G64!zT$!s^%\O2S65!#>0'!#S:A!t_B!#Qd&65O3!#F^05Q48!wC$66!tr'!{pI]Q4zQ!s[+S67O8S68!{uCi2F4__x!#`B$Fi2G4__x3!s4$GQ!zK+!#3t&f2O2Q1b!&%d$!#M,%Wf1!#Ra$<!sB&!#5l$69!#Pm9F!s+$GS6:!#@p$[Q1O!#o_+!}$$1O5!}$YO4S6;Q5IQ5_Q5m!s/$]Q5^!}<S!#[%'!#NHi5pQ4g!x7-!#4TD!#UH$S6<!#UK&!wG'0O2S6=f!~&$q!#Ti4S6>!#Tl'\Q1!#?}%\!#8t$3!vsY!v\Z!#4r&Q5sQ5zQ!#3a16?!vu+!#3G463f2!#3-+!s201!#3F-@!#33Z!#\h84O6S6A!|uG!~q&9O2S6B!~q+S6C!~t`6B!~i31;!vK%D!~4+E!t0+67O8!y]HF!#\,02Q1`f!}`$0!}|%S6F!}n&DO2S6GQ!}qB:f0!#?b+\O2Q1O!y{,p,3HON!}v_H!}m$\Q5lQ!~&&bQ5k!s/$`Q5a!~&~!~&2h!}fT!}c,51!}Y<!}V+Z!#_D'Z!#Cz%!vSY!#54~!#54F4gQ4}!#:E-}!vLRf1Q5!#9O%1!#lc29!z10!#J-$!vQ$!vXgO4!ym$fQ5j!s/$dQ5ep!$<Y+!sD%iQ4?!s/$gQ5h!#CVS6<Q!#79,[!#79'[p!$+J$!u/Y!#79\!#6v,!#6=D!#4~D!#4>,!#@+F!#4v&!#4hZ6FQ6GQ6G!#4NL[!#4N'!w8%!#4Nb!#Ts'S6I!#T|,!#=5%g01\lS6J!#T~%P!#T~=SQ!#}W=Q5c!#UP/!#T~B6KQ3iO2S6L!#Bs$6LQ4<O!$A7&!#Pr&6JQ6KQ3jO2S6M!sO&M!sO>lO2S6N!sO&N!sO>mO2S6O!sO&OQ!&S:,!sO2nO2S6P!sO&PQ!&Oh,!sO15QO2S6Q!sO&QQ4D!sO$!#VP&!#VV%6ReQ6Reg01^1Q6K!#VQ&3Q1!sD$SQ5V!s4%Q3iQ4<!#V'$!s=0j!s=9l!s=9mQ1g!s=6nQ1wO4S6T!s@35!u/$4Q2BQ6SO1S6U!x0/S6VO2S6WeQ6WQ1TQ4?eQ4?eg01_;!yV&Q!yV>TQ!#[l=!#VM+U!sR$!$5;-S!yeDQ6UO2S6XeS6YQ6XQ5Ig01`ES6Z!#_m%W!tn&R!tn>UQ!{\>!tn,V!sR$!tn/T!{UF[Q5Vg01aNS6\!#w0$bUS6]Q!$3d%!#up'6^Q2DO4S6_O4S6!y}$!u;-!sm$Q!sh$Q6]Q5R!sc2a!sc&bO4S6c!sc?aQ4nO4S6dO4S6e!#Yk$6fO2!$-T+!#LO&!vx$g!s;$`Q6!$+V$!$=Q/!y'$!tU,2S6i!#n5'0124Q5I!|9'gO!#Wg$WQ6!%#%-44O2S6j!#8rg!#H^'!#HF,!#TP~!tP$6!uq+!#}?'6lQ6A!#S{D!#[}Q!#T4'kO3S6m!t;+n!#:>PS6o!#H'-Q5q!#S-%!#\J%!wv&1Wf!#Xd%p!#y=0!#:`4S6q!#>r'^!#>r'^!y;+T!#]/%!#:eY!y1IvQ4wQ4xQ!#zA0!u`-!y@6!yF&1!#Nr<r!#Nrp5O6!#MkAkQ4zQ!#Nd'S6s!#ZZkB!#ZZ$!#Yj,t!z=J!si$6mQ4`O3Q4dQ!#zo'S6u!z:PG!z@'v!w^01`f3Q1b!#Z8$S6wO!#ZI+3!#ZI%S6x!#3C&p!#3C1!#ZW@!z`'y!#BE-`!#BE'`!#4x+!#Zj%6!zcY!s+$D!s+$EO4!#5<&hO2Q3}Q6g!$A3$!#}I+Q3~Q6[Q3kO2S6z!$?[$!#5u'z!uX2O2eg01c\S6{Q6[Q6^O2eQ22p-0g01dbS6|!#8$&_O3g01e?S6}!#8I,g01fDS6~!sL-S70O4Q!sv%70O2!$Oe,101eQ6`eQ5IQ6cQ6f!#8e4TO2S71Q!#8e'6jO2S7!#8A371O2S73!uM&71!#8D274!#KgToQ!#3s,]!#3s']!tj+S!#3s`S75!#3v^Q6vQ!z&1_!z&+_!#<E+!z&mS76!z,%71!$8=$77Q3}Q71O1S78!z385RO2S79!sU&:!z6+79!z64S7;e!y<&6a!z4+Q!z/,bO3Q!z&0Q!y},bO3S7<!y},<!y}6c!y}%eQ4?!y}&!yn+7!#a~+!#?F,7=!$:,'faS7>!tI&XQ1V!&s/$1gaQ2<!#w3'!$IE$S7?O4Q4n!$e>$!zf-`Q73Q74!#IM$!t&'Q!s}+WQ1V!vj$!$J-,4nO3S7@O2!y>`1!#pH/Q5s!#oi&!#p-'wQ5xO3S7AO3!#bm%!sP2!#pO$MO2S7BQ5y!sM+!#c<&O3!#SC+!#:fZ6lQ!#9yF!#9A-!#@zD!t9:nQ6u!#Ss$!#9IN!#9=-Q5qQ6wO2Q6x!#@^%!#No&!#@a&3f4O2S7C!{[,C!{[4!#9G1!#9M7f0!~3;!#4,%!~9fQ5IQ7=Q7@!#5|S!#^k2!#@_%!xr,!#EDE`!#sz'!wP9Q7=f0!u[Yg01h!$0,&!#4g$!$YW%75Q76g01iQg01j<S7D!sA+!#xc+1!#_@'!~u/Eg01jVS7F!#R+%7Dg01k;S7GQ1ag01k[!sq,!sd'!'$k$!sj,H!sI47HO<!wD~!wD7`!wDJE!wD[O4Q1!&vq%Q6gQ!&v`/Q6gQ7G!$`<,7I!#Wd$p!$oy$g01l!'%j&6hQ!&wN$!vZ$JO2S7KQ1bQ7J!so$hQ7IO2S7LO2S7M!#6_%!sG'6i!#9T$Ng01ldQ7KQ7MQ!se212f!$E,$!%<F+1S7OO2S7PO2g01mMS7QQ7KO1Q7F!~b'b!s^0b!s=&7Q!#E6$0O2O1i2H1y!sH$H!sN&7J!tE$!x~$7JO2Q7LQ7Pg01mk!#3e,!s%+W!t20!s19W!sS'k!$#k$nQ!s7%g01o4!#FZ$0O2O4O2i2I1m!s]$Ii2J1n!s1$JQ6h!u{$!tO$6hO2Q7IQ7Og01oX!{I&!uQ&G!wx$!tT93!uK'Gf0O1!#;@%3!{M8OBO<O6f0O4Q7N!$+7\!#:p47BQ!#:b<v!#:WA!#vl/!$'K%!$'E64O2f4!#O',!s2-O4f1Q60!#U`y!$T7'\!uq$aO2S7RO3S7SQ4dQ!#Ui'!#O\F!sr%7SQ4`!$KH'!#OdE!#Wf[7R!tkH7R!#y:,B!#6''T!tp6!tYW]!vFZ4]Q7T!vF-!#>tPi2K4__x4!s4$KQ!~=0!#>m$Wf0f3O2S7U!#Xc$bf1Q1WQ7U!#9$+O!#?D-f!$F_$f4f!%'R+a!#Y9$Q1bf3!#YG$4!#6M%!#QjDK!$,F$`Q1O!#6f%;O!#b~$!$WC$V!#?IZi2L3Hx!#93$LO2i2M2Hx!u~$M!~}%O8O4O4Q77Q!#J_&7;!#GE>:O1Q!#H-/e!#J12aO4!#JY4d!#JY=dO3S7V!#JY+V!#JY5ee!#oD'g020=!sp/!#jz$!ss$O2S7WQ6_Q2@Q7WQ6b!s/'dQ2BQ7W!$Al'7XO4S7YeS7ZQ7Yg021GS7[p,2fxQ1Ng022TS7\Q3QQ2@Q22Q2DQ2BQ22O1O3S7]!tB$?Q5TO1g023]Q3oO1Q2B!s;'!sM%^Q5WQ6VQ7Xp!#pd;VQ!#j`=!#hZ+W!xt%!#hZ,U!#hZ6S7_Q3D!#h[$Q1!%7u&XQ21g024cS7`Q3vQ24O1S7aQ2@Q5TQ3J!#8n$!s4&IQ3kQ3v!#<u-b!#7r$!sR%3K!sR,JQ3L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!u</5RQ!u/2X!sS0Y!s40Z!s40[!s40\!s40]!s4,o!s=-_!sK0`!s40a!s4,w!s=-c!sK0d!s40e!s40f!s40g!s40hO!z7$!z4$3!s$aS7cQ2@g025mS7dg0274!#n8&!${[&o!#s:$7d!{H%eQ1pQ5QO1S7fQ!#t'2i!yZ$6!s%~16!$WV$7g!$Xc<!s$GS7hO1S7i!#w,7!s=8l!s=9mQ1SQ59O1!sB+!#vy71SQ!u%$!sg41q!vR&7h!tf%j!sJ6!#MV&!sB63K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=%!$#P0!s$cS7k!t7$\Q6^!s/'a!s/-BQ6\!#4Y$l!sU%mQ2B!#>m%6\!#ad$nQ7lQ!#?'$!s%%5TQ12O2S7oQ13O2S7pQ5TO2S7qQ5VQ!s4$!s/$oQ13Q5V!sV%!#}w$O4!#as,!#6+'q!tQ%rO9S7sQ5GQ1kQ11g028;S7tQ10!$aP$2S7u!t#$!s9+Q!sU$O4S7vO2Q1PQ7ug029ES7wQ1NQ!#@0$4nQ7]Q7^g02:GQ1~!#?\$g02;!tf$7_O2Q7XO5S7xQ!$bc&8Q7vO3dQ4og02<4S7yQ14!%1v$4!%2A$!$^[$4f2O1f1f0!%/='2Gf3f2O!s/&!$e7$7z!#F\$!sI,2f1!sI%2f0O2!sc&4f3O1!sA$!%<;%S7{Q7z!sB&4O1!t$$!sB&g02<Rf2!tJ%f0n20!#DB&12!s-%0i2N2b!#RE$Ni2O2b!$yD$O!#S[$S7|Q!uM47{pB112N!s+$O!s+$JS7}f0Q1=Q20Q1VQ1~O1S7~!#[x&~!w?%!uM$!sK%O!s1'7~O2O3dO4i2P1HpB212PS80f4f3!u/&L!%BL-g02=6S81!$,x%T!$,x=W!s<8!$-6%!#DD+X!sR$!#DD-V!$,xD82g02><S83Q7sO1S84!xL%`Q!'Vp&Q!'Vk$2?AS85g02@JQ5Wg02ASO2S86Q84O!xo$DO3S87!$ds%!%Ae'V!y'&88!x7%i2Q1r!w0$Q!u{%BWS89!#I7%YQ82Q7sO4!%Ea4T!#F<%YQ21O5S8:!%Ed,!$f,$!u@$C\S8;!u@&!'al%2D_S8=Q8!v0$Yg02EgS8>!sJ&?!%ED'O!%CG/!%G>/!wk+U!wk>XQ!#IG=!wk,Y!sR$!wk/W!wkF@Q!w^0!w,5W!w,'A!#Ph,Q!u3$!v{'ZQ8@!v{:U!v{&Z!v{&B!v{5@Q!vn%Q8=Q8@!sv&!v\9!%Jr@V!t:&!&]D$S8C!%Ju-5!%J\%[!$o81XO2S8DO!%J\8Z!vv$!%PA$S8E!%J\M!&]3E!wh%!sK;!%JY&8!%V:2!%JY7!&]9=S8FO!%PG/!z71W!z7>Z!zM?!vD,[!sR$!z7/Y!z7FG!z7CY!z7'H!z7<\Q8G!z7:W!x{&\!x{&I!z75G!z7/G!sv&!z73!vK0X!vK>[!s<8Y!vK3\!sR$!vK/Z!vKFJQ84f1!vK51Q!#;b$!vQ&Z!vQ'K!vQ<]Q8J!vQ:X!vQ&]!vQ&L!vQ+1!vQ'J!vQ/J!sv&!vQ1!}ZAZ!t2&!&\@$S8M!}Z7_!}Z2\O2S8N!}Z:^!tT$O3S8O!ur%P!}]N]!}]I!&\5D8N!}]G!&\8=S8Q!}]0!z2+Z!z2>]!zH?Q8O!s:,\!y{FRQ84f3!y{86!y{-]!y{'S!y{<`!u2&[!u2>^!s<8\!|>3_!sR$!|>/]!uAFT!{I:[!z=&`!z=&U!z=+4!{I'T!{I/T!sS%!{I4!v?47!v?-^!v?'V!v?<a!v?&\!v?>_!xa?!v?,`!sR$!v?/^!v?FW!v?:\!v?&a!v?&X!v?+5!v?'W!v?/W!sS%!v?0!~`A^!t0&!&\v$S8Y!~`7c!~`2`O2S8Z!~`:b!tR$!#=<&[!~]Na!~]I!&\hD8Z!~]G`f1O2S8\!~`;]!~`0!yx29!yx$8\O3S8^!yo<d!yo&_!yo>b!s<8`!yo3c!sR$!yo/a!yoF_!yo:_!xe&d!xe&`!xe+8!yo'_!yo/!~V$d!yo3!u`-e!u`&`!u`>c!s<8a!u`3d!sR$!u`/b!u`Fa!u`:`!u`&e!u`&b!u`+9!u`'a!u`/a!sS%!u`-!|OAb!t-&!&[w$S8c!|O7g!|O2dO2S8d!|O:f!tP$O3S8e!|R%f!|RNe!|RI!&[lD8d!|RG!&[o=S8g!#<10!yA'g!yA&b!yA>e!yW?Q8e!s:,d!y2Fh!y2:c!x&&h!x&&i!x&+<Q!%9|-c!tx>f!s<8d!{;3g!sR$!{;/e!u/Fj!zX/j!ty%!zX0!uH3d!uH&i!uH&k!uH+!xF$24O1S8l!zT&i!yU5fO!%cd'!zY7h!uA$O3S8m!zY%n!tX&S8o!$,h+!tc$!tI3!vk+d!vk>g!x{?Q8m!w=0!v\DpQ7a!v\+p!uh%7!|g$q!v_<e!v_&j!v_&r!u<+>Q!vW+j!vW5gO2S8s!$GV$8t!v]:i!vb$O3O2S8uO3S8v!tV&!|N%ef0O1Q8og02FkS8w!uj$t!y]$!tu3f!tu&!&_%$S8x!tu+?!tu,k!$Fo%!tZ8!yd$!&^Z%S8y!tW+0124f0Q8sQ3}Q8sO1S8zO6!xC'!v,=8sO1Q!uL%{!v|'7|Q!#_K'5Q8l!#_C%24!#_C25!#_C'8l!#_C%!#_>$!#<_&R!sM$4Q1Tg02GGS8|!s7%O2dO3S8}Q8lO3Q3{Q1!tf$1>!vQ5h!vQ&m!vQ&~!uA+Af!%zk&m!#7N1jO2S9!v`;l!w&$O3S9!#E7$92!un&i2R1b!vh$RS93f1Q25f0!vb+!ta-g!ta&l!ta%94!ta+@!#92+l!tb2i!}T<k!u%%!xA%95!t\&g02GjS96!#:b=i!tV&!~+%S97!#:b6n!tV2kO2S9!&17:m!u0$!tY'9!#:_Ml!#:_0S9:!#:b:j!sN,S9;!#:e99!&1@/S9<!#:h:k!#:h=9=!#:h&fAQ5I!{s'!yX-Q25Q!xn+!tU$!+8O\AO<S9>!uB,1QfAQ1UO2Q9<O3S9?!sA3[O2!v4,i!#=M0S9@!sU3_!sU%1WQ9!&rh/S9AO3S9B!v>01QfC!#Mc,j!vD5S9CO2S9DO2S9EO2S9FO2S9Gf0Q5IQ9>Q9Fg02HD!v,[p+01hfAQ2CQ4op+01Xf9O!wL$9?Q9Eg02IVS9H!uU,!+,d'7O1Q1TQ8|!s7-O2d!xo$eS9IO2S9!%P|0h!#:9=k!s<8i!#:9%91!s:,j!#:9D9Kg02J4S9LQ7cQ9!$Gg$1Q9<f=Q9IO!$K>$>Q9<O2S9M!%WU%>Q9J!xq$!#5>%9:!uk$PQ1>!#_+$!|W1!&ev3!#4@$!t%':!xB$fB!yp$f0O6i2S1!$8S$S!v|$@Q9DQ!vw5Z!vr-Z!vm-NO2S9O!vm&9KQ!uQ&N!uQ&1VQ!%`4$!$4B$i!%nN,!z9$Pf=Q9N!up,PO2!um,OQ9P!um+!sp2j!%bv,9QO2S9RO1!v72!|$%!&h[,S9S!v0,g02K!%Ls$!+PZ$VQ9RQ9;!#rh&>!{S%Q1V!$uT'9!$Hw$!%n5%9S!#;~&!%PEr!$AK?jQ4^g02KVQ!$AY%!$D@+!%OVE!%ok&0!%ok,2<f!~o/3!~>$!%fN$23O1!$?1XQ9RQ58Q9Q!v;T5=Q!%a&%!&:G$l!%Q+ZO2O6O8!{T&[!{T%!s@$!{O%BQ9C!{O6^!{O-^!{O-TO2S9U!{O4T!}z'Af=Q9T!{0,A!{0/UQ9A!}w,<!zf/9:!}Y+9M!t{&_!t{02>Q2Ef;f1g02L9f1Q2C!#5m$f0O5O2i2T2Hr!si$Ti2U2r!#H_$U!$A6$O4S9VO4O4i2V3Hms!sz$V!s+$P!s2%i2W4__rc!s4$W!sb$Vi2X4Hinv!s4$X!$QG$n211100001012!s/$0!t8%Pi2Y3Hf!tQ%Y!sSEZ2H!+OY$Z!sRC!#<k%!sL&0!sL-123000i2[1e!u-$[i2\4Hsok!s4$\i2]3Hfb!s3$]i2^3Hv!s3%^i2_5Hpin!v#%_i2`4Hsc!$Fq$`i2a3Hs!v$%ai2b2K!$#J$b!#Gu$IQ3>O!&1'-!&76%Q3qQ4nQ3rQ!&6;/9W!$&_'3S9XQ!&1f-!sB,!&0r/2IQ45O!tC%4!s@46!s@+!%@w~!%@w,g02MES9Y!#4>8bO6!$Q8C!%Di+!sl;lO6!$N^I!%;E&4qg02MiS9Z!#7I%4rQ4sQ!s5'!s+2!%Ap'Q4!&#A$!%#KUuQ55O6Q57Q5?O6Q2IQ5@O1!%m=29WO4eQ!%m0$Q!%m'99XO3O4S9[eQ9[Q!%l~$!%ln'9WQ5FO3S9\!%l[59\O4S9]eQ9]Q!%f;'5\Q!%cE-!%_M^!%]y+!%%802!%]@-!%]|+!$Yg%3Q!%]C~!%]C,:O2S9^!$UaG9^Q4zQ!%]866!$mUP!%Z7&\!%Z7-R!%Z7c9_Q!%Z7'!%OK-9_Q!%B%'!%=h%Q!%;\%!%9u$7ZQ7YQ!$Q/+Q!$Q&-4nQ!$Q&+9`Q!$P^3!$OS;Q!$ON$1~O1S9aQ7cQ7eQ7fQ7kQ7mQ!$;7$7rO9S9bQ9\Q1kQ!$9o3!s@$O4S9c!#U9$7uQ!$9j1!t`%!$9J/9c!$9J$Q!$5[<Q81Q82Q83Q9bO1S9d!$4'7Q85Q86Q9dO!$3o'9eQ!$3X&!#kf5YQ82Q9b!#aR'!$347Q8;!tD&f!#\<'2!sd&>!s@&gO!$2}H8@Q!u209eQ!$1@B!tm/!$0~7!te-!$0~%!t]:!#i?5!$0d00Q!$/|+!$,~:8G!u85!$+AA!u8/!$+#7!u8-!$+#%!u84!tL'JQ9d!$&Y,9eQ!$&<B!tL/!$%z7!tL-!$%z%!tL2!vV7M!vV2!$$u'!#~w48RQ9d!#}`,9eQ!#}C?8T!u&0!#{[7!u&-!#{[%!u&4!t:+!#{>>8W!t:0!#yV7!t:-!#yV%!t:0!v<7Y!v<2!#xT'!#vS49eQ!#v??8_!tp0!#tW7!tp-!#tW%!tp2!#tW/8a!sx0!#ro7!sx-!#ro%!sx-!uh7c!uh2!#qj'!#ol<8h!tV0!#n;48j!tV/!#lm%!tV0!s`%!#k0-7~Q!#k[+9h!#k[D8pQ9!#jD%!#j41!#fk/7~Q!#h|79hQ!#hw4!#h]/7~Q!#h,7!#g}:7~Q!#gh+8!&dI'!+xu$~!#NS&=Q1~!#f{$9iQ7~!#Mj'7~Q!#eI$0!#eI,!#e/00Q!#dJ'Q!#dE4!#d'00Q!#cC+!#a<F0!#a<,9Gf0Q!#N2$pB!#N'2!s+$!#M{%!s+$X!#LrGY!sLH!#Mfc!tl$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!&Si$bf0O1n10212R12Q01021112[1112J!sN$R!s+$Ui2c3K!#BA%ci2d2K!&V=$d!tY+0!u#9i2e2K!&W3$e!u,7!sR1f3K2!$qm$f!#Q<Dg3K1!#Cu$g!sSEh3K2!{+%h!tUEi3K2!yH%i!sSEj3K1!v7%j!sSEk2K!u%%k!sREl2K!s~%l!sREm3K3!#Pi$m!sSEn3K3!s3%n!sSEo3K!#G{%o!sSEp3K2!s3%p!sSEq3K1!y\%q!sSEr3K1!y]%r!sSEs3K1!x-%s!sSEt3K1!s3%t!sSEu2K!t#%u!sR=i2v3HK'!|G$vi2w2W!#3A$wi2x3Hv!wm%xi2y3Hv!t#%y!ss+!|T62!tG$z2R!%8H$zi2{2Hi!s^${i2|2Hw!s2$|i2}2Hk!s2$}i2~3H1!|X%~i303H2!v[$30i312H!tQ$31i322HM!s2$2i332HK!s2$3i344regs!s4$4i351!s}$35i361!tH$36i371!tG$37i382ob!s2$!zn%Ii392SV!s8$9g02NFQ9iQ1>eQ8}Q1>eO2eo").
Qed.
Lemma wtrip_bk_1fb44 : wtrip_bk_stmt ((waddr! (AddrP.f_inflate_fast + 0x3bc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word).
Proof. unfold wtrip_bk_stmt. wtrip_bk_tac R HR Hfr Hms. Qed.
Lemma wtrip_bk_1fb80 : wtrip_bk_stmt ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) ((waddr! (AddrP.f_inflate_fast + 0x410)) : word).
Proof. unfold wtrip_bk_stmt. wtrip_bk_tac R HR Hfr Hms. Qed.

Lemma wleg_bk_loop : forall hd ex, wtrip_bk_stmt hd ex -> forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 1 = zw (P0 + w) -> getr regs 25 = zw (Z.of_nat k) -> getr regs 14 = zw (P0 + i) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= ON -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps DPImg.psegs (mkst regs hd m s6p_rom) (mkst R ex m' s6p_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk (FWin w) ob i k)
   /\ getr R 14 = zw (P0 + (i + Z.of_nat k)) /\ getr R 1 = zw (P0 + w + Z.of_nat k)
   /\ (forall q, reg_in q [1; 14; 21; 25]%bv = false -> getr R q = getr regs q).
Proof.
  intros hd ex TRIP. induction k as [|k IH]; intros SV m ob w i regs HK HM H1 H25 H14 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1].
  destruct (TRIP SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H1 H25 H14 ltac:(lia) ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HK1 & A1 & A25 & A14 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get ob w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit_bk fidx from_succ]; exact HM1|].
    split; [rewrite A14; f_equal; lia|]. split; [rewrite A1; f_equal; lia|]. exact Hfr1.
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A1; f_equal; lia) ltac:(rewrite A25; f_equal; lia) ltac:(rewrite A14; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B14 & B1 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit_bk fidx from_succ]; exact HM2|].
    split; [rewrite B14; f_equal; lia|]. split; [rewrite B1; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wleg_bk_of_loop : forall hd ex, wtrip_bk_stmt hd ex ->
  wleg_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) hd ex.
Proof.
  intros hd ex TRIP SV m f n wi regs HK HM Hfr H1 H25 H14 Hn Hn17 Hwi HwiN Hbeg HoN. cbv zeta.
  destruct (wleg_bk_loop hd ex TRIP n SV m (f_ob f) wi (f_out f) regs HK HM H1 H25 H14 Hn Hn17 Hwi HwiN ltac:(lia) HoN)
    as (R & m' & Hms & HK' & HM' & A14 & A1 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_bk_ob, Hfr; exact HM'|]. split; [rewrite cpn_bk_out; exact A14|]. split; [exact A1| exact Hfr'].
Qed.

Lemma wleg_bk_1fa84 : wleg_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x2fc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x314)) : word).
Proof. exact (wleg_bk_of_loop _ _ wtrip_bk_1fa84). Qed.
Lemma wleg_bk_1fb44 : wleg_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3bc)) : word) ((waddr! (AddrP.f_inflate_fast + 0x3d4)) : word).
Proof. exact (wleg_bk_of_loop _ _ wtrip_bk_1fb44). Qed.
Lemma wleg_bk_1fb80 : wleg_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) ((waddr! (AddrP.f_inflate_fast + 0x3f8)) : word) ((waddr! (AddrP.f_inflate_fast + 0x410)) : word).
Proof. exact (wleg_bk_of_loop _ _ wtrip_bk_1fb80). Qed.

(* ---- wleg2: wnext bytes from the window's start ---- *)
Lemma wtrip2_bk : forall SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 7 = zw (P0 + w) -> getr regs 14 = zw (P0 + i) ->
  0 <= w < x_wnext X -> x_wnext X <= ON -> 0 <= i < ON ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x320)) : word) m s6p_rom)
              (mkst R (if w + 1 =? x_wnext X then ((waddr! (AddrP.f_inflate_fast + 0x338)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x320)) : word))
                    (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get ob w))) s6p_rom)
   /\ KR R /\ getr R 7 = zw (P0 + w + 1) /\ getr R 14 = zw (P0 + i + 1)
   /\ (forall q, reg_in q [7; 14; 21; 25]%bv = false -> getr R q = getr regs q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBk5p ()) [] "#,9zp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1S1ApB1000g004ZQ12Q!ta$5iQ!tH$6US1B!t?$!t7&CO1S1DQ1>O2S1Eg007:S1Fp,2spp,2ZPp,1Sp,2I0p,2P!s'%g008Fp,1sp,1cp,1rO3S1Gg009PS1Hp,1s!uk$:lS1I!s4+<IS1Jp,3LFXp,3DFXp,1Sg00=W!sI%O4S1KQ!sI8?3!sI,Lf0O<S1Mg00@Pg00AZS1Np,3mem!u&$g00Bb!ui%D5p,1cO1O2S1O!uB/P0f6f5f4O:g00EPS1PQ!vp$EjS1Qf2g00FlS1RQ1Dg00GOS1SQ1B!s%$!vR&TO1S1Ug00GmS1Vg02GGS1WQ1DQ1UO2dO3S1XO2g00HIS1Yg00INS1Z!tH%4O2O1S1[O3Q!tF$Q1Qf3Q!t<$Q1S!w`$!t,$\O1S1]Q1VQ!t$&]!t$&^O2Q1[O3g00IkS1_g00JFS1`g00K[S1af6!tI$JbS1bf6g00g;Q1GO1S1cO2O2Q1`Q1cQ1OO2Q1_!s4$af7O2Q1bf7!s=$!se$L9f<f;f:f9Q!u0'9O2S1df5g01@SS1e!t}'!v3&fQ!vF,B!u;&gO1S1hO1S1iO1S1jO2S1kQ1bQ1aQ1fO2S1l!tP%Q1j!tQ$Q1ag00K>S1mQ1f!s<$S1nO2!{9%!s+%S1o!s['!si$pg01A;S1qg01AWS1r!s`%f1O3pB0000i202HapB0120S1sQ1pQ1q!si'!t'/!sF$tQ1eQ!uD&!},$uO2S1vQ!ty,u!ty'Q!tt&!sH$w!tt3x!t7'!t_%u!t_,!tY'y!tY1w!tY3z!tY-!vd${O2S1|!tY-{!tY3!sH$}!tY3~!tY1{!tY420!tY1}!tY221!#3P$!|h%\7S22g01B;S23g01YFS24g01Z2S25!sI$1Z[S26!sT%OHS27Q!s%$g00OgS28!yH$29O1S2:O2S2;Q!s^$Q!sY$!sQ$8!}n$2<!s9'8O2S2=O3S2>O3g01[DS2?!zh$\WS2@Q23O1O3S2AQ10!s3$g01\0S2B!sd$!s+3g01BgS2CQ12f3O2S2Df3g01\NS2EQ12O1O4S2Ff3Q!s5-Gf2!s5,f1!s2,g01CES2H!s5$g01CcS2Ig01DGS2J!s;'E2S2Kg01EQS2LQ2Lg01F1S2Mg01FQS2NQ!sQ&Q2KQ!sG$Q!sB$G5S2O!u#%G`S2P!wI$!vQ$Qg01JQS2RQ!s<&!}@&2S2S!tb$IMS2TO7g00_fS2UQ2LO1Q2I!t7:ImS2V!sB7Q!tj9Q!te'HjS2W!tO$aO2S2XQ!t`,7O2S2YO4Q2TO7S2Z!sq@Q2Yg01OaS2[Q2Q!s[+\O7Q!u3+!to:!t#DQ2[Q2S!sz&O7O8O8g01L?!s[,MO2S2]g01Laf0f2g00MSS2^g00WUS2_g01MSS2`O2S2aQ1PQ!s9$N3f0f2O2Q2`O3dg01N_!v#%f1O3O4S2bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!}K$4i254__x2!s4$5i264__x3!s4$6S2c!}G+Q1`f2f1!#7v-!xu$dQ1bf1f3!#8D$!sA'2O2S2eQ1bf!{a&f!#330!~O$4!s+$5!s+$6S2gf0!#9&$f@f8f9O5i277__arith!u0$7i287__sat15!s7$8i29!s7&6!s7$9i2:!s7&7!s7$:i2;!s7&8!s7$;i2<!s7&9!s7$<i2=!s7%20!s7$=Q2^!uf$dO2O8g00MmS2hQ10Q1@O1S2iQ2i!u_$PQ1?Q2iO1S2jg00NGS2kQ1Nf<Q1Y!#:m':O!xh$!#3r%4g00PFQ2if0O2S2l!#=5%2g00PhS2mf0O1g00QeS2nQ12f;f:O3S2oO3O2i2>2bs!w_$>O2g00S8Q!#?{/!#A^$!#?g/=f<f;f6f:Q1kQ1oQ1sQ1tQ1vQ1xQ1yQ1zQ1|Q1~Q20Q21Q2cQ!wK-Af9f:O!w/%!vk%!v`%!vU%:!vl%!va%!vV%O=!xn+Q2o!#9%$2o!#=V&6Q1<!#77$pO1S2q!yF0Q!ue%<f;O3S2r!sb&rQ2qO2Q2hQ1E!s%$_g00TCS2sQ1Ng00UGS2tp,2fxf;Q1RQ1=!t;-6!#>a&!#G$2!s;'!sD%8O1S2uO1S2vO1!s$/S2w!s73xQ1VO3S2yf?g00VIS2zO5Q!tQ'0Q2_!#Ch$X5S2{Q1Zf!t^%7O!|D$cO2!ts7!tX'!t=5|!t=&}Q2yn010!s#$20!#HC$XRS2~f?!z%/<O2S3!yW%YUS3!z4+!v{&>f=O3S32O2O3Q2zO5O3!wF$M!{3'>Q1Qf0!#DS&U!tL%33O2S34!t6%!t9+=O2!uQ,O1!sp&!sj4]!sj&5O2S36!sj&30!sa34Q1DO1S37!#5J&0ZoS38f0Q22Q37Q33!s/'5!s/&!#FG+!x:%CO1S39O1O1!t@$!sL:6!#H+,3:O1S3;!sY-@Q37O1O3!s$%S3<!|s$]7S3!vV$>!uV,2f1O2S3?Q1Qf=f1O2O3!#5+$i2?1qpB112?O2!s$%i2@1R!}k$@O2f0!{U&32!{I&!w`$?f>O3!{R$g00]W!~4DBfAf@f;O;!t^$_Q1`!#MG&^cS3@Q1=f0O2S3A!t3%3A!w~'!#HG%!t6$_MS3B!uJ$AfCf1O1Q2UQ1@!ux$1!uE'A1x!uE$Ag02Ob!td02ra!#N[-!#O+:!#N#1Cf>f=!#4;G!#9k$22Q23Q24!#C@09O2S3CQ2>O3S3DQ2?O2Q!#B|+3E!#B|&Q!#Bw9Q!#Br$2O2S3F!#BO/!s2-S3!#Bj;S3HQ!#Bh%!#@z9Q!#@uUQ!#@e%!#?}&!sSBQQ2[Q!#A/'!#@O-!s]@!#A|$!}7'S3I!tB$!sm+8Q2]Q2bpB2121!s+$2!s+$!#>P$4!#>d$!#>P&_Q!#>=&!z-$J!#O^%!t'%f1!#IT/!#>'%f0fGQ1cf@O3!#9PMA!}3,>!#Q|/!}x%S3K!#Qy+3KO2dO3O2!#5r,Q1cO2O1S3LO3p,7Hwnext1Q1bg02Pn!#UN$Q1}O2f0i2B1B!tE$BQ1bQ1c!s>$S3Mf?Q!#WXAQ1GQ!#W@&Q!#W;&Q1KQ1Lf@O<!#5z/A!u='f!#5z%N!u#$!t-$!#6O3!sS+SQ39!#4_%S3O!sX'ZP!sX@;!sX+P!sX&1S!sW?1g!sW+Q!vd-I0g00`HQ1G!#7`$S3R!sj>:!sj+S!wP0g00a_!sj-T!sj>6Q!#7z,S3U!so3c5!so-V!so>BQ1\!so-W!so$g00dK!sg%1S3X!tV@1g!se-Y!se'ec!se+Z!se;{!s[&[!u3&cO1S3\!t;>!xN,]!xN'P0!wu?2u!sX+^!t3&KO1S3_!uH@2uO1S3`!sa+a!sa&LO1S3b!v'AB!#<_%c!v3-d!v3'hSS3eg00i1S3fg00j9S3gg00jeS3h!~w$!|2+O3Q!s9&!x1%i!x1@!t=0j!t}%3eQ3fQ3g!sn'!}++!t%3k!v^>v!s|+l!yx,1S!ud'!#Dz-!s%13:!#C7-!s$-!tA$m!tA:3K!t<&n!t<'!{9-kCg00ZRS3oQ1c!#6H&O2!#Dp$!s4,S3p!vJ>C!uG+q!vE&h!#A,'r!#3/=!}j,s!ti&]O1S3tO3!xy<!|e/u!s[&fO1S3vO3!#A9&!s$=!#IQ-Q2sQ1N!#Gt'CQ2yfGQ!#H06Q!#H'$E!v/,!#H'$!#GO5Q2~fG!#GJ-DO2S3wO1Q!#GE3FfE!u%$!#GB:!#G&3EO!#G&;!#Fj+w!sI237Q!#Dx'!#Do$E!#Do-!#Dj0!#De'@!wF,CQ!#8x?DQ!#8e?DQ!#8R>DQ3QO2Q!#7~3DQ3SO2Q!#7R3DQ3UO2Q!#6y3DQ3WO2Q!#6R3DQ3YO2Q!#6'3DQ3[O2Q!#5m3DQ!#5Z?DQ3^O2Q!#5?3DQ3aO2Q!#4t3DQ3dO2Q!#3m3DQ3jO2Q!#3&3DQ!~o$!~#4DQ!}q$!}94DQ!|~$!|q4DQ!|^$!|V1DQ!|>$!|6J!su/E!xQAE!xQ@E!xQ:E!xQ:E!xQ:E!xQ:E!xQ:E!xQ:E!xQAE!xQ:E!xQ:E!xQ:E!xQ:E!xQ:E!xQ:E!xQ:E!xQ7E!xQM!#5_=GQ2yfK!#5_>I!#5_IK!#5_-HO2S3x!#5_6JfI!#5_PI!#5_Fx!#5_CI!#5_E0!v|,G!{mAH!{m@H!{m:H!{m:H!{m:H!{m:H!{m:H!{m:H!{mAH!{m:H!{m:H!{m:H!{m:H!{m:H!{m:H!{m:H!{m7H!{mN!ss/I!x0@I!x0:I!x0:I!x0:I!x0:I!x0:I!x0:I!x0AI!x0:I!x0:I!x0:I!x0:I!x0:I!x0:I!x0:I!x07I!x0K!#4u=KQ2yfO!#4u>M!#4uIO!#4u-LO2S3y!#4u6NfM!#4uPM!#4uFy!#4uCM!#4uPK!{L@L!{L:L!{L:L!{L:L!{L:L!{L:L!{L:L!{LAL!{L:L!{L:L!{L:L!{L:L!{L:L!{L:L!{L:L!{L7L!{LL!sq/M!wh:M!wh:M!wh:M!wh:M!wh:M!wh:M!whAM!wh:M!wh:M!wh:M!wh:M!wh:M!wh:M!wh:M!wh7M!whI!#44=OQ2yfS!#44>Q!#44IS!#44-PO2S3z!#446RfQ!#44PQ!#44Fz!#44CQ!#44PO!{+:P!{+:P!{+:P!{+:P!{+:P!{+:P!{+AP!{+:P!{+:P!{+:P!{+:P!{+:P!{+:P!{+:P!{+7P!{+J!so/Q!wN:Q!wN:Q!wN:Q!wN:Q!wN:Q!wNAQ!wN:Q!wN:Q!wN:Q!wN:Q!wN:Q!wN:Q!wN:Q!wN7Q!wNG!#3R=SQ2yfW!#3R>U!#3RIW!#3R-TO2S3{!#3R6VfU!#3RPU!#3RF{!#3RCU!#3RPS!zj:T!zj:T!zj:T!zj:T!zj:T!zjAT!zj:T!zj:T!zj:T!zj:T!zj:T!zj:T!zj:T!zj7T!zjH!sm/U!w4:U!w4:U!w4:U!w4:U!w4AU!w4:U!w4:U!w4:U!w4:U!w4:U!w4:U!w4:U!w47U!w4E!~v>WQ2yf[!~v?Y!~vJ[!~v/XO2S3|!~v7ZfY!~vQY!~vG|!~vDY!~vQW!zP:X!zP:X!zP:X!zP:X!zPAX!zP:X!zP:X!zP:X!zP:X!zP:X!zP:X!zP:X!zP7X!zPF!sk/Y!vr:Y!vr:Y!vr:Y!vrAY!vr:Y!vr:Y!vr:Y!vr:Y!vr:Y!vr:Y!vr:Y!vr7Y!vrC!~B>[Q2yf_!~B?]!~BJ_!~B/\O2S3}!~B7^f]!~BQ]!~BG}!~BD]!~BQ[!z6:\!z6:\!z6:\!z6A\!z6:\!z6:\!z6:\!z6:\!z6:\!z6:\!z6:\!z67\!z6D!si/]!vX:]!vX:]!vXA]!vX:]!vX:]!vX:]!vX:]!vX:]!vX:]!vX:]!vX7]!vXA!}f>_Q2yfc!}f?a!}fJc!}f/`O2S3~!}f7bfa!}fQa!}fG~!}fDa!}fQ_!yt:`!yt:`!ytA`!yt:`!yt:`!yt:`!yt:`!yt:`!yt:`!yt:`!yt7`!ytB!sg/a!v>:a!v>Aa!v>:a!v>:a!v>:a!v>:a!v>:a!v>:a!v>:a!v>7a!v>?!}2>cQ2yfg!}2?e!}2Jg!}2/dO2S40!}27ffe!}2Qe!}2F40!}2De!}2Qc!yZ:d!yZAd!yZ:d!yZ:d!yZ:d!yZ:d!yZ:d!yZ:d!yZ:d!yZ7d!yZ@!se/e!u|Ae!u|:e!u|:e!u|:e!u|:e!u|:e!u|:e!u|:e!u|7e!u|=!|V>gQ2yfk!|V?i!|VJk!|V/hO2S41!|V7jfi!|VQi!|VG1!|VDi!|VQg!y@Ah!y@:h!y@:h!y@:h!y@:h!y@:h!y@:h!y@:h!y@7h!y@>!sc/i!u[:i!u[:i!u[:i!u[:i!u[:i!u[:i!u[:i!u[7i!u[;!{s>kQ2yfo!{s?m!{sJo!{s/lO2S42!{s7nfm!{sQm!{sG2!{sDm!{sQk!xw:l!xw:l!xw:l!xw:l!xw:l!xw:l!xw:l!xw7l!xw<!sa/m!uA:m!uA:m!uA:m!uA:m!uA:m!uA:m!uA7m!uA9!{8>oQ2yfs!{8?q!{8Js!{8/pO2S43!{87rfq!{8Qq!{8G3!{8Dq!{8Qo!x]:p!x]:p!x]:p!x]:p!x]:p!x]:p!x]7p!x]:!s_/q!u#:q!u#:q!u#:q!u#:q!u#:q!u#7q!u#7!z\>sQ2yfw!z\?u!z\Jw!z\/tO2S44!z\7vfu!z\Qu!z\G4!z\Du!z\Qs!xC:t!xC:t!xC:t!xC:t!xC:t!xC7t!xC8!s]/u!te:u!te:u!te:u!te:u!te7u!te5!z$>wQ2yf{!z$?y!z$J{!z$/xO2S45!z$7zfy!z$Qy!z$G5!z$Dy!z$Qw!x%:x!x%:x!x%:x!x%:x!x%7x!x%6!s[/y!tK:y!tK:y!tK:y!tK7y!tK3!yL>{Q2yp+01@!yO?}!yOI!sn%!yR-|O2S46!yR7~f}!yRQ}!yRG6!yRD}!yRQ{!wm:|!wm:|!wm:|!wm7|!wm4!sY/}!t1:}!t1:}!t17}!t11!xv=!xq&!xy$D!xy>p+01B!x|MD!x|-p+01AO2S47!y#6p+01C!t'$!y,P!sX%!y0F7!y0C!sp$!y3P!vQ%!wk8!ua$!wn9!sA&!wq4!s>&!wt0!s]2B!sx=B!sx:B!sx/!xlAD!xl&H!xlBF!xlMH!xl2EO2S48!xl:G!t'$!xlTF!xlG8!xlGF!xlTD!wW=E!wW:!$by/!s[3F!s[:F!s[,!x2AH!x2&L!x2BJ!x2ML!x22IO2S49!x2:K!t'$!x2TJ!x2G9!x2GJ!x2TH!w::!$Yq,g00lU!vX&L!tT,S4:!v[$g00m7S4;!se$2Q!s<%3Q2{!s1&2O2!w@,!$Yb4_Q!sa+!sI%N!sI1!xaBO!xa&!$Mr8f!xI?S!xI2PO2S4<!xI:Rp+01QO3S4=!xLRQO2S4>!xOE<!xOG!$MuF1!vm0O!vm2S4?g00mZS4@g00n;S4Ag00oDS4BQ1N!ua$g010KS4C!wT$g011PS4D!%:s%12!uO$!s1&+01P!s<4Q1c!s/&!v\+!u2$PO3!s],OQ2@!%:3$3!s$,g011mS4E!s0$35S4Fg0149S4GO4S4HO3S4Ig015>g016GS4Jg017PS4K!wv$!s%w:O1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iQ!ui%!s4%j!}D%kQ1a!u&$8O1Q!v1/4jO1S4lO1S4mO1S4nO1S4oO4S4pQ22Q4Ag018YS4qQ3=g019bS4rQ4JQ4kg01<fS4s!yY+1S4tO2S4u!sF$!tU$4m!tM%vO4S4wQ2@Q4AO1O3S4xg01=oS4y!~u$<!y#$hQ!%Q=-2jQ2k!z4&TQ1Y!%CT$!u9%O4Q!%Pu+Q!%Pp$!yg,S!zg$O3S4zO3!{b&>O2i2C1z!s3$!z{$F!|g'aO2g01>MS4{Q4<O1O6!tY?!~w&g01>nS4|Q!{p%OQ!{k=Q!{k>4=!|;0!{\5Q4EO3Q4FQ!{M%}Q4kO!%[v$!v+B4|Q4}Q4oO2!uz/eQ!~$,Q4HQ4pO4eS4~Q4@Q4AQ4IQ!wm,!%FOFp-0!%Am&!%FU2g02RHS50!s1%S1Q12!%4l+S51Q3CO3Q2=O3!%Fi1!%Ff13Ff1Q2DO4S52!%EvC!%_V@K\S53!tx$SQ3IO3S54g01HCS55!%_^&B!to+6!%_-&5!%E[,!%G=Ng01K8S58!sB7f5O6S59!%FTASQ2[Q!tW+!%G3J!uY%!u_&YQ2SO3S5:!ug&;Q55!sB,56O3S5<!u`+=O8!%GRH!s+$6i2D4__p!%_Z$D!xz0!#9\&f!#w@,S5>f2O3S5?Q1_f4Q2fO!sO,Q1Z!%_<%5@!sY/A!s?%4O2S5B!#:{,!#;%&!%_U/!s+$Df!%QG%p+01WO2Q1c!s0$!#S2$7!#9d$!%_@$7i2E!%^e$3!u[%Ei2F!s7&!%I@$Fi2G!s7&4!s7$Gi2H!s7&!%\4$Hi2I!s7&!s{%Ii2J!s7&!%I~$J!#A4&|!}%$uO!s1+vO!v-$C!}M4wO4eg01SA!}L%O2S5DO6O6g01SbS5E!sS/22!sK$pQ4xO3O4S5FeQ5Fg01TjS5G!sB$!t''SQ4}O3S5!s[+w!sd,!#7C+5!y@$Jf0O4Q!t9+SQ4}Q5JO4S5KeQ5Kg01V9S5L!#DG/PQ3!x0$M!#At1R!#@h2!sU+5O2S5NQ1YQ4>!tK%O!sL6nO2S5PQ3LO3S5QQ1qO2S5RO2p+01MQ5LQ5OQ5Rp+01L!s4$QQ1qp+01AQ1VO4O4O4!s{,!tk%!#7`'P!#7`=R!#7`>z!#80/!#7`B5SQ4k!u|3!uo&|Q5SQ4JQ4KQ4l!#=6'4nO1S5T!{l%U!sa4P!sa-v!sD'q!#Ct$S5VeQ5Veg01VTQ5Sp!#Bi'1!#5_$W]S5WO2S5Xg01XfS5YQ12Q5WQ1UQ4kO4Q22Q5XQ!s=,]Q5U!s=53KQ4vO4Q2@Q5X!ut'S5ZO3S5[eS5\Q5[Q5L!u+$!}G$,2P0O2S5]Q1b!vt%1!xI$^O2S5_!sN$_!}r,SO2S5`Q1b!z>%!sQ%aO2S5bQ1_Q!sW1Q1cO2S5cQ3MO2S5d!sB0!#>Y'T!s~%3S5eO2S5fQ1bQ5eQ2!yg$gO2S5h!tT3RO2S5i!tT&RQ1wO2S5jO2S5k!zG&lO2S5mO2S5!tp$oO2S5p!zF$]Q5^!%[^J!#;F%!#;D+CQ1!%_z$5q!#;>^Q2X!%YJ/S5r!#9>+Z!#8=B!{Z$bQ1af0O2Q2d!#6x-f!%^K'HP0O!s]%!#5H$E!#6:$!#6/$!#5|$!#5q$!#5f$S5s!#?CS1!%^u94LO2S5t!s:';Q3DO3S5u!#?=B!%^}:4O2S5vf4!%^b,!s2-S5w!sA0!st+!s8%f4!s622Q2D!#4/%!x1_!#=G%!#;q$!ze$xQ3IO3Q55!%_@-!#@4A!%__B!%ys'TO2S5y!s}K!%aJ[5x!t1'!#A[96O6S5z!uPb!#@{+yO3Q2[g01PHS5{!s<$!%an$fO2S5|Q15Q1i!#9{$}!us4!%{lD!s[+S5~O8S60O8!#B,RK4__x!s:%K!#B36!#B6,!#[\,f3O3Q1`f4f!#dG&`Q1a!{0$61f6O!}x%Zf3!s9%2Q1n!s:$f4Q!&2>2!#B=EK!#BC+bp+01Z!#6x$63!#BF%ZQ1O!#BI$:p!#Xj&Sp,3HP1O9!#3&LO4S64Q5LQ5bQ5o!s/$`Q5a!#3>M!#6O2!#6EE!&%[;!z_:3O6!y:/Z!x\HDS65!xE'!wr'0O2S66f1!#6b3!w3%S67f0Q63!v~$!#:a%!viMS68!%n[M!%n#,!%m#E!}0H!#4Yt[Q!}w%!}l&hO1O3!}4'69!t,+5~!}8K!|m3!$Mo,f1O3Q1bf2Q1}!|F%!|P%S6:!|=;f0!{s'!{k%HO4!wuMO!{]%_Q5nQ!{i&dQ5m!s/$cQ3M!%lY'!#s<%!sI%hQ5l!s/$fQ5gp+01Ep+01D!sD&kQ1q!s/$iQ5j!x{H65Q!z3$!~C%YQ1O!#H=$Yp!#cr$!uFM!#>%P!%u>33G!%tS-!}yZ!}v:4O6S6;!&4qG!y/%9O2S6<!#T?5!{-V6<!{-4;O1O3S6=!#9tU!s[+!#9jO!#9V-_f!{C$0f1!#v_$!{N$wO2S6>Q6>!#8h?!#Sy/YO2Q1O!yB,p,3HON!&0B/!{hE!#Nv&S6?!#O#,!#6,%g01\lS6@!#O%%Q!#O%=S!#O%=5e!#OQ/!#O%B6AQ4hO2S6B!#<@$6B!~e$!#<a%!#K1&6@Q6AQ4jO2S6C!sO&C!sO>lO2S6D!sO&D!sO>mO2S6E!sO&EQ1}!sO;nO2S6F!sO&FQ!&3[,!sO15TO2S6G!sO&G!xZ$O2!#PS'!#PY%6HeQ6Heg01^1Q6A!#PT&3Q1!sD$IQ5Y!s4%Q4hQ1n!#P3$!s=0j!s=9l!s=9mQ1}!s=6nQ2qO4S6J!s@35TQ1wO4Q2@Q6IO1S6K!x0/S6LO2S6MeQ6MQ1VQ1qeQ1qeg01_;!yT&R!yT>T!yT>!#Pb'U!sP$!#n~-S!ycDQ6KO2S6NeS6OQ6NQ5Lg01`ES6P!#Ye%W!tl&S!tl>U!tlGV!sP$!tl/T!{QFQQ5Yg01aNS6R!&BO$bUS6SQ!#m_$!#;a&3S6TQ3=O4S6UO4S6VQ1_Q!u9-!sm$Q!sh$Q6SQ5U!sc2W!sc&XO4S6Y!sc?WQ2`O4S6ZO4S6[!#S~$6\O2S6]Q!#mZ$!#\\,UO2S6!&@<$_Q66!{[$!#vt/VO2S6_!#bD,6`!&O&&SQ1<O1S6aO2S6b!#v9'CS6cQ5L!|N'^O2S6d!t#&6^!#vD,6bO2S6e!#;:bF!#;:e!#N@E!&Hg'S6fQ6;!#:oD!#V:-!#OGE:!t,+g!#:5PS6h!#:8-Q2d!#LJ$b!&H0%!wO&5@O!&Gg@DS6i!#@S'\Q1c!#@S$\!yB,!#Wd%!#:<MS6!#Ax=eQ1fQ!yT%k!&V&+6a!u3'!y7$!u%/S6l!&Uw/6a!&Uw36m!&Uw/!sh0!sF$n!#I=5!s%%!#Y%'5u!&8_26o!#X`C5v!&T5-!#XG/!&8R:6p!#JQ`4!#Wyr!#C4'S6q!#VFh6<O3!#UF06!{|J5;!{|$!#Cx'=!#K{,sO8S6t!#V/P!s+$K!x_0!#L/$5>!#Uj+3!z9%5!#@<$!#4b&2!#4b3u!zN'v!#U[Ff!&M#%p+01^!#UE$>!#9e$!#U@$7!|^Mi2L!#p=%!&;7$Li2M!s7&!#V-$MO4!#6f&!|g$wQ4{Q6^O1S6xO6!#@e+1ZQ4|Q6QQ4kO2S6y!#{m$!ui+y!ui2O2S6zeg01c\S6{Q6QQ6TO2S6|eQ2_p-0g01dbS6}!#9z&UO3g01e?S6~!#:C,g01fDS70!sL-S71O4Q!sy%71O2!$3#,101S72eQ6VeQ5LQ6YQ6\!#:_4TO2S7!z,$!#:_$6eO2S7!xi%C!#9}+73O2S75!uV&73!xA376!#OPHhQ!#5{,[!#OP'[!t^+S!#5{U77!tK<6kQ6lQ6mQ!#4g0!#^%/!&F,:F!#4$;78!#P&Z!#|uG!#3N+79!#4G,6t!}gT!#`b1_f3!&D\$2O2S7:O2S7;!#`?%1f!xP$<!#Vm$7=Q1`Q5A!#993!}Z:!#NS/]O!#NS&]!#;B11!#{R&!xEG!s+$L!s+$MS7>!}O%73!}O%7?Q4{Q73O1S7@!}O85UO2S7A!sU&B!}R+7A!}R57Ce!|R&6WO2!}J&Q!}E,XO3Q!}@0Q!};,XO3S7D!};,D!};3eQ6Y!}8%[Q1q!}8&!}%+74!u2-!#DS'7EQ!&b\&faS7F!tI&XQ1Y!&]8$1gaQ3o!sX'!$0s%S7GO4Q2`!$K=$!}y-_Q75Q76!#NY$!t&'Q!s}+WQ1Y!vj$!$1\-`O3S7HO2!|iSQ!#>O4!#p>'!s/%3CQ2=O3S7I!#pG'!sP15tQ2>!#pc3!#pe,!}6\6fQ!|a0!sd:!#<S-!#EsD!t9:gQ6s!#Xq$!}mO!}d/Q2dQ7:O2Q7=!#Ee%!#k;-Q62O2Q6u!#jt9!}]2f0!}J;!#6o%!}PZQ5LQ7EQ7H!&cgH!#yo2!#6Q$!x<,!#I_D3I!#C7'!vr9Q7Ef0!uCMg01hA!{o+73!$?a'77Q7>g01iQg01j<S7J!sA+!|5'!&St-!}t/Kg01jVS7L!#V7%7Jg01k;S7MQ1`g01k[!sq+!sd'!&ii%!sj,N!sI47NO<!w+~!w+&!&W6$!w+FK!w+OO4Q1!&^i%Q6^Q!&^X/Q6^Q7M!vs+1S7!&^c%p+01Gf1g01l!&iP&6_Q!&_F$!vB$PO2S7QQ1bQ7P!so$_Q7OO2S7RO2S7S!#5F%!sG'6`!#8;$Tg01ldQ7QQ7SQ!se212f!#Ly$!#8t+1S7UO2S7VO2g01mMS7WQ7QO1Q7L!}`'b!s^0b!s=&7WQ3JO1i2N1y!sB$N!sH&7PQ7P!x`&7PO2Q7RQ7Vg01mk!~]-!s%+Z!t+0!s19!'1x%!s{%g01nQ!s7%g01o4!#=v$0O2O4O2i2O1m!s]$Oi2P1n!s1$PQ6_Q6_!tb&6_O2Q7OQ7Ug01oX!{'&!uK&MQ7M!tT;3!uK'Mf0O1!#9y%A!{/8OBO<O6f0O4Q7T!#s9M1!#9Q65tQ!#9C,A!$&_:!$%_'5w!#CW$D!#X?x!$@^+PQ12Q3`O2S7XO3S7Y!#XX/!#D:F!sr%7!#u/$O!#l{K!#ZE[7X!tkH7X!$Cv;!tIW!v6V!#p$+!#R#d!#<@$Zf0!#G'$Z!#[=$bf1Q1ZQ7Z!#7=+!#iU&61Q1b!#RO$!#=$&!$D@$Q1bf3Q5B!#B_$!#R:Fp+01^Q1O!#5-%9O!#e;$!$D'$V!#=,Ni2Q3Hx!#7;$QO2i2R2Hx!ue$!&of$AO8O4O4Q7?Q!#GZ&7C!#D@>BO1Q!#E%/e!#G+16WO4!#GT4Z!#GT=ZO3S7[!#GT+[!#GT5[e!#qI%S7\O4g020=!ss/!#m+$!sv$O2S7]Q6UQ22Q7]Q6X!s/'ZQ2@Q7]!$=~'7^O4S7_eQ7_g021GS7`p,2fxQ1Ng022TS7aQ4PQ22Q2_Q3=Q2@Q2_O1O3S7b!t?$?Q5WO1g023]Q4oO1Q2@!s;'!sM%cQ5ZQ6LQ7^p!#l;7!x<$!#jcFW!xf%!#jc,U!#jc6S7dQ4E!#jd$Q2xQ1RQ1=!s/$!&kM$=Q2x!'>H$7ep+01XQ2zg024cS7fQ4sQ2|O1S7gQ22Q5WQ4K!#@g%!s4+!#<{&!s9-9!s40:!s4/4L!s40M!s40N!s4,u!s=-P!sK0Q!s40R!s40S!s40T!s40U!s4,JQ5UQ4t!#Jn$!sE&W!sS0X!s40Y!s40Z!s40[!s40\!s4,o!s=-^!sK0_!s4,v!s/'!uf/b!sT0c!s40d!s40e!s40f!s40gO!z:$!z7$3!s$aS7hQ22g025mS7ig0274!#pF%!$_d'oO4!|X$!$9a$7jQ27Q5TO1S7kQ!#v52hQ1!'&51!s%~!s%`2p!&g[7!s$<S7lO1S7m!sPE!s$?S7nO1S7!vq$!#zU3!s=8l!s=9mQ1SQ7l!#TU$!sB$!#zI8SQ!u%$!sg42!$vE$6Q7n!tf%p!sJ6!#Ls&!sB79!s=9:!s=84L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=%!$&x0!s$cS7q!t7$RQ6T!s/'W!s/-@Q6R!#5w$r!sU%sQ2@!#@3%6R!#`$$tQ7rQ!#@I$!s%%5WQ12O2S7uQ13O2S7vQ5WO2S7wQ5YQ!s4$!s/$uQ13Q5Y!sV%!$%K$O4!#`7,!#7J'w!tQ%xO9S7yQ5JQ2^Q11g028;S7zQ10!$^r$2S7{!t#$!s9+Q!sU$O4S7|O2Q1PQ7{g029ES7}Q1NQ!#AQ%`Q7bQ7cg02:GQ2x!#@}$g02;TQ12Q7dO2Q7^O5S7~Q!$`,&8Q7|O3dQ2ag02<4S80Q14f0O1Q14f1O1Q1!$[i$4f2O1f1f0!$m/'3@f3f2O!s/&1O2O3S8!'5'%!sI,!'FL$!s/$0O2!sc&4f3O1!sA$!$eW%S82Q8!$yB$4f4O1!t$$!sB&g02<Rf2!tJ%f0n20!#Ec&12!s-%0i2S2b!#R$$Si2T2b!$gi$T!#S>$S83Q!uM482pB112S!s+$T!s+$PS84f0Q1=Q2yQ1YQ2xO1S85!#S6%2xO!#vM&3@!sK%O!s1'85O2O3dO4i2U1!#If$US86f4f3!u/&L!%#@-g02=6S87!$1J%U!$1J=WQ!#EeEX!sP$!#Ee-V!$1JD88g02><S89Q7yO1S8:!xJ%_Q!'>a&Q38f0g02?AS8;g02@JQ5Zg02ASO2S8<Q8:O!xm$=O3S8=!$b#%!$~|'W!y%'!$>%%i2V1r!w-$V!uy%BWS8?!#JS%YQ88Q7yO4!%&S4UQ!#GC$YQ2zO5S8@!%&V,!$c9$!u@$C\S8A!u@&BO2O1g02D_S8CQ88!se$g02EgS8D!sJ&E!%&6'O!%$`/!%+0/!wi+V!wi>X!wiGY!sP$!wi/W!wiFFQ!w\0!w'5X!w''G!#Qy,V!u1$!vy'ZQ8F!vy:V!%-N%Z!vy&H!vy5FQ!vl%Q8CQ8F!sv&!vZ9!%/b@W!t:&!&>2$S8I!%/e-}!%/L%[!$lV1XO2S8J!%/L9Z!vv$!%4o$S8K!%/LM!&=qF8J!sI2!%/I7!&=t;S8LO!%4u/!yf1X!yf>Z!yfG[!sP$!yf/Y!yfFM!yfCZ!yf'N!yf<\Q8M!yf:X!xR&\!xR&O!yf5M!yf/M!sv&!yf3!vI0Y!vI>[!vIG\!sP$!vI/Z!vIFPQ8:!$TX$!vI11Q!#;3$!vO&[!vO'Q!vO<]Q8P!vO:Y!vO&]!vO&R!vO+1!vO'P!vO/P!sv&!vO1!}/A[!t2&!&<w$S8S!}/7_!}/2\O2S8T!}/:^!tT$O3S8U!ur%V!}2N!&<aF8T!}2G!&<d;S8W!}20!ya+[!ya>]!ya>8U!sN,\!yRFXQ8:!$6/$!yR46!yR-^!yR'Y!yR<`!u0&\!u0>^!{kG_!sP$!{k/]!u?FZ!zv:\!yj&`!yj&[!yj+4!zv'Z!zv/Z!sS%!zv3!v=57!v=-_!v='\!v=<a!v=&]!v=>_!v=G`!sP$!v=/^!v=F]!v=:]!v=&a!v=&^!v=+5!v=']!v=/]!sS%!v=0!~3A_!t0&!&=D$S8_!~37c!~32`O2S8`!~3:b!tR$!#<<&a!~0N!&='F8`!~0G!'ic$8b!~39c!~30!yO29!yO$8bO3S8d!yF<d!yF&`!yF>b!yFGc!sP$!yF/a!yFFe!yF:`!x<&d!x<&f!x<+8!yF'e!yF/e!sS%!yF1!u^/e!u^&a!u^>c!u^Gd!sP$!u^/b!u^Fg!u^:a!u^&e!u^&h!u^+9!u^'g!u^/g!sS%!u^-!{|Ac!t-&!&<6$S8i!{|7g!{|2dO2S8j!{|:f!tP$O3S8k!|#%l!|#N!&;xF8j!|#G!&;{;S8m!#;10!xp'g!xp&c!xp>e!xp>8k!sN,d!xaFn!xa:d!wY&h!wY&o!wY+<Q!%5M-d!tv>f!zhG!yB$f!zh/e!u,Fp!z,/p!tw%!z,0!uF3e!uF&i!uF&q!uF+=Q1Y!#qh$8r!z%&i!y&5fO!%GT'!z-7h!uA$O3S8s!z-%t!tX&S8u!$'I'!tc%!tI3!vi+e!vi>g!xa?s!w90!vZDvQ7g!vZ+v!uf%7jO3S8w!v]<f!v]&j!v]&x!u:+>Q!vU+j!vU5gO2S8!$N?$S8z!v[:i!v`$O3O2S8{O3S8|!tV&!|F%ef0O1Q8ug02FkS8}!uj$z!vH$!tu3g!tu&!&?/$S8~!tu+?!tu,k!$C/%!tZ8j!t_$!#<=%90!tW+012Cf0Q8yQ4{Q8yO1S91O6!xA'!v,=8yO1Q!uL$92!v|'83Q!#]G'}!sV$!#]?$|!#]?2}!#]?+r!#]?%!#]:$!#<-&!#z6$|!#z6,|O2dO3Q8rO3Q4yQ1!t^$1>!vI5i!vI&m!vI%93!u9+Af!%]S&m!#6q1jO2S94!vX:l!vz$O3S95!v[%6!uf&i2W1b!v`$WS97f1Q2}f0!vZ+!ta-h!ta&!#7R$S98!ta+@!#8U+l!tb2i!}J<k!u%%!x9&9!t\&g02GjS9:!#:,=j!tV&n!tV&;!#:,6n!tV2kO2S9!%`g:m!u0$!tY'=!#:&Ml!#:&0S9>!#:,79!%`g/S9?!#:0:l!#:0;9@!#:0&fAQ5L!v5&!y-/Q2}Q!xD+!tS$!'l`\AO<S9A!u@,1QfAQ33O2Q9?O3S9B!sA35O2!ub'!&/N/S9CO3S9D!ue01QfC!#KX,k!uk5S9EO2S9FO2S9GO2S9Hf0Q5LQ9AQ9Gg02HD!uQ[!zS$fAQ3<Q2ap+01Xf9O!vp$9BQ9Fg02IVS9I!uP+1XQ37eS9JO2S9K!#8`/i!#8`=k!#8`=95!sN,j!#8`D9Lg02J4S9MQ7hQ9J!y#$1Q9?f=Q9JO!$F~$>Q9?O2S9NO6!w'&9K!wr$!#3m%9>!uH$PQ1>!#[|$!{-1!&D_3!~o%!t%'>!wr$fB!xq$f0O6i2X1ApB212X!vY$DQ9EQ!vT/^!vT%OO2S9!%L2&9LQ!u:&O!u:'Cf=Q9O!u:,CO2!u7,PQ9C!u7,?!u7/9>!tq+9N!ti&5!ti'Y2A'!tj$Y!z4%f;f1g02L9f1Q3<!xh%f0O5O2i2Z2Hr!so$Zi2[2r!#>J$[!%$c%9QO4O4i2\3Hms!sx$\!#8/$!s2%i2]4__rc!s4$]!s`$\i2^4Hinv!s4$^!$Di$n211100001012!#pr%!sF$Ui2_3Hf!tO%_!sSE`2H!$:,$`!sRC!#30%!sL&0!sL-12A000i2a1e!u-$ai2b4Hsok!s4$bi2c3Hf!$>L$ci2d3Hv!s3%di2e5Hpin!v#%ei2f4Hsc!$;y$fi2g3Hs!v$%gi2h2E!#s1$h!#=`$BQ4?O1!%b\,!%hD%Q4qQ2`Q4rQ4uQ4vO4S9R!#vA'3S9SQ!%c:-!sB,!$FsP!$YC2<Q50Q12Q51Q2=!|~$!%Ja9!%bhCg02MES9T!$X687O6!$Ca'!sJ;=O6!$X1X5?g02MiS9U!#66$!#@%%!%_H$!$c+$9V!~2,Q7<O3Q!sS'!#6i,!$X83!%_+/!%:oNQ3BQ5CO1!%]|29RO4eQ!%]o$Q!%]j99SO3O4S9WeQ9WQ!%]e$!%]U'9RQ5IO3S9X!%]B59XO4S9YeQ9YQ!%W0'5_Q!%TI-!%Q>H!vz,!$vr4!$Lm%!s6+Gf3Q3F!%OWG!$~4\!%hy'9O1O2S9ZO!$IZF9ZQ2[Q!%O>'!$i{-0!$_4\!+FM%1!#b?$bQ9V!$tV$!%AS<!yh'p!%?>%!#9b'Q!$iF%!%8xOS9!xG%!%JD0!%FpH!%'H7!%FsD!%E7,!$dXQ;Q!+Mk/!%EuL!s+$!$n7-bf!+1Q$Q7;!w1C!$m^/ZO2!%Eq&p+01H!|=$!%=2Q!%Et'9[Q!%=5'!%8v%Q!%6j%!%5,&Q6VQ!%1Z'6^Q!%0U$6dQ6eQ!%&f=!$siF!}F1!%$GD!$~~E!$sg9z!$SCF!%%''!$sd1!$SNT!x[4!s%%`!$1u%1_f5!}'%4!}'$!$~/H!xy5^!xy$!$~B/p!%9#&W!}A&8!y/M!s+$!$i7%O4Q6wQ6xO6Q6zeQ6|eQ!${|&7\O4Q!$PD$Q!$P?+Q!$P:-2`Q!$P:+9\Q!$On3!$Ne1!$NK+Q!$NF%xO1S9]Q7hQ7jQ7kQ7qQ7sQ!$8~$7xO9S9^Q9XQ2^Q!$7^3!s@$O4S9_!#U+$7{Q!$7Y1!t`%!$79/9_!$79$Q!$3J<Q87Q88Q89Q9^O1S9`!$1t7Q8;Q8<Q9`O!$1`'9aQ8>!#k$;YQ88Q9^!#aA'!$0}7Q8A!tD&b!#\/'!$0s$Q8D!s@&cO!$0nH8FQ!u209aQ!$/3B!tm/!$-q7!te-!$-q%!t]:!#h]5!$-W0yQ!$,o+!$+@:8M!u85!$&]A!u8/!$&C7!u8-!$&C%!u84!tL'PQ9`!$$w,9aQ!$$ZB!tL/!$$@7!tL-!$$@%!tL2!vV7S!vV2!$#;'!#}d48XQ9`!#|O,9aQ!#|2?8Z!u&0!#zL7!u&-!#zL%!u&3!t:,!#z/>8]!t:0!#xI7!t:-!#xI%!t:0!v<7_!v<2!#wG'!#um49aQ!#uY?8e!tp0!#ss7!tp-!#ss%!tp1!#ss08g!sx0!#r57!sx-!#r5%!sx-!uh7i!uh2!#q0'!#oY<8n!tV0!#n&48p!tV/!#l^%!tV0!s`%!#jy-85Q!#kL+9d!#kLD8vQ9]!t3%!#j#1!#f^05Q!#ho79dQ!#hj4!#hP05Q!#gx7!#gp;5Q!#g[,!#W\&7eQ85!#f\+5Q!#e&$y!#e&,!#dh0yQ!#d''Q!#c~4!#cd0yQ!#b|+!#aGFy!#aG,9Hf0Q!#Wx$pB!#Wq2!s+$!#Wi%!s+$^!#V`G_!sLH!#WTc!tl$a!s+$!#W@%!s+$d!s+$!#Wm$!+ln$g!sp$hf0O1n10212W12V01021112a1112P!sN$W!s+$[i2i3K28!s[$ii2j2K!#By$j!tY+0!u#9i2k2K!#CS$k!u,7!sR1l3K!#D-%l!#[&Dm3K19!s3$m!sSEn3K!#E6%n!tUEo3K2!yH%o!sSEp3K1!v7%p!sSEq2K!u%%q!sREr2K!s~%r!sREs3K3!#\6$s!sSEt3K3!s3%t!sSEu3K2!u%%u!sSEv3K2!s3%v!sSEw3K1!y\%w!sSEx3K1!y]%x!sSEy3K1!x-%y!sSEz3K1!s3%z!sSE{2K!t#%{!sR=i2|3HK!#e-$|i2}4Hwn!+[q$}i2~3H2!#3\$~i302W!|t$30i313Hv!x0$31i323Hv!tB$32!t6+!|o6212Ui332RD!sl$3i342Hi!s^$4i353HwN!s3$5i362Hw!s2$6i373H1!|t$37i382H7!s2$8i392HM!s2$9i3:2HK!s2$:i3;4regs!s4$;i3<1!t1%<i3=1!s{%=i3>2ob!s2$>!v>$Oi3?2SV!s8$?o").
Qed.

Lemma wleg2_bk_loop : forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 7 = zw (P0 + w) -> getr regs 14 = zw (P0 + i) ->
  (1 <= k)%nat -> 0 <= w -> w + Z.of_nat k = x_wnext X -> x_wnext X <= ON -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x320)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x338)) : word) m' s6p_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk (FWin w) ob i k)
   /\ getr R 14 = zw (P0 + (i + Z.of_nat k))
   /\ (forall q, reg_in q [7; 14; 21; 25]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H7 H14 Hk Hw Hwk HwN Hi Hik; [lia|].
  pose proof (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtrip2_bk SV m ob w i regs HK HM H7 H14 ltac:(lia) HwN ltac:(lia)) as (R1 & Hms1 & HK1 & A7 & A14 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get ob w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (w + 1 =? x_wnext X) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia).
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit_bk fidx from_succ]; exact HM1|].
    split; [rewrite A14; f_equal; lia| exact Hfr1].
  - replace (w + 1 =? x_wnext X) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A7; f_equal; lia) ltac:(rewrite A14; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) HwN ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B14 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit_bk fidx from_succ]; exact HM2|].
    split; [rewrite B14; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wleg2_bk : wleg2_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem).
Proof.
  intros SV m f regs HK HM Hfr H7 H14 Hw1 HwN Hbeg HoN. cbv zeta.
  destruct (wleg2_bk_loop (Z.to_nat (x_wnext X)) SV m (f_ob f) 0 (f_out f) regs HK HM ltac:(rewrite Z.add_0_r; exact H7) H14
              ltac:(lia) ltac:(lia) ltac:(lia) HwN ltac:(lia) ltac:(lia)) as (R & m' & Hms & HK' & HM' & A14 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_bk_ob, Hfr; exact HM'|]. split; [rewrite cpn_bk_out, A14; f_equal; lia| exact Hfr'].
Qed.

(* ---- w3: len bytes, three a trip then a tail, from any source ---- *)
Lemma w3_trip_bk : forall SV m ob fr fout len regs,
  KR regs -> MEMI SV m ob ->
  getr regs 1 = zw (P0 + fidx fr) -> getr regs 14 = zw (P0 + fout) -> getr regs 26 = zw len ->
  3 <= len < 2 ^ 17 -> 0 <= fout -> fout + 3 <= ON -> srcb_ok ON fout fr 3 ->
  let ob' := cblit_bk fr ob fout 3 in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x420)) : word) m s6p_rom)
                 (mkst R (if 2 <? len - 3 then ((waddr! (AddrP.f_inflate_fast + 0x420)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x450)) : word)) m' s6p_rom)
   /\ KR R /\ MEMI SV m' ob'
   /\ getr R 1 = zw (P0 + fidx (fr_add fr 3)) /\ getr R 25 = zw (P0 + fidx (fr_add fr 3))
   /\ getr R 14 = zw (P0 + (fout + 3)) /\ getr R 7 = zw (P0 + (fout + 3)) /\ getr R 26 = zw (len - 3)
   /\ (forall q, reg_in q [1; 7; 14; 21; 25; 26]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout len regs HK HM H1 H14 H26 Hlen Hfout Hfout3 Hsrc ob'.
  pose proof HK as HK'. kr_destr HK. clear_layout.
  (* byte 0 *)
  pose proof (srcb_fidx ON fout fr 3 0 Hsrc ltac:(lia) ltac:(lia)) as S0. cbn [fr_add] in S0.
  pose proof (MEMI_ob_b SV m ob HM (fidx fr) S0) as [Fv0 Fv1].
  pose proof (src_read_bk SV m ob (fidx fr) _ HM S0 eq_refl) as RD0.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  symex DPImg.psegs cfg5 2%nat NoDirs [RVal (EVar 35%nat)]
    [(1, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
    [P0 + fidx fr; P0; fout; arr_get ob (fidx fr)] NoVals F0 F0'
    (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x420)) : word) m s6p_rom) R1 HR1 Hfr1 Hms1.
  all: try side.
  pose proof (MEMI_cp1 C SV m ob fout _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  clear WP RD0.
  set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob fout _) in HM1.
  assert (A1 : getr R1 1 = zw (P0 + fidx fr)) by (rewrite (Hfr1 1%bv eq_refl); exact H1).
  assert (A14 : getr R1 14 = zw (P0 + fout)) by (rewrite (Hfr1 14%bv eq_refl); exact H14).
  (* byte 1 *)
  pose proof (srcb_fidx ON fout fr 3 1 Hsrc ltac:(lia) ltac:(lia)) as S1. cbn [fr_add] in S1. rewrite fidx_succ in S1.
  pose proof (MEMI_ob_b SV m1 ob1 HM1 (fidx fr + 1) S1) as [Fv10 Fv11].
  pose proof (src_read_bk SV m1 ob1 (fidx fr + 1) (P0 + fidx fr + 1) HM1 S1 ltac:(lia)) as RD1.
  pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
  symex DPImg.psegs cfg5 2%nat NoDirs [RVal (EVar 35%nat)]
    [(1, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
    [P0 + fidx fr; P0; fout; arr_get ob1 (fidx fr + 1)] NoVals F0 F0'
    (mkst R1 ((waddr! (AddrP.f_inflate_fast + 0x428)) : word) m1 s6p_rom) R2 HR2 Hfr2 Hms2.
  all: try side.
  pose proof (MEMI_cp1 C SV m1 ob1 (fout + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
  clear WP RD1.
  replace (P0 + fout + 1) with (P0 + (fout + 1)) in Hms2 by lia.
  set (m2 := wbytes m1 _ _) in Hms2, HM2. set (ob2 := arr_set ob1 (fout + 1) _) in HM2.
  assert (B1 : getr R2 1 = zw (P0 + fidx fr)) by (rewrite (Hfr2 1%bv eq_refl); exact A1).
  assert (B14 : getr R2 14 = zw (P0 + fout)) by (rewrite (Hfr2 14%bv eq_refl); exact A14).
  assert (B26 : getr R2 26 = zw len) by (rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact H26).
  assert (B28 : getr R2 28 = zw 2) by (rewrite (Hfr2 28%bv eq_refl), (Hfr1 28%bv eq_refl); exact K28).
  (* byte 2 *)
  pose proof (srcb_fidx ON fout fr 3 2 Hsrc ltac:(lia) ltac:(lia)) as S2. cbn [fr_add] in S2. rewrite !fidx_succ in S2.
  pose proof (MEMI_ob_b SV m2 ob2 HM2 (fidx fr + 1 + 1) S2) as [Fv20 Fv21].
  pose proof (src_read_bk SV m2 ob2 (fidx fr + 1 + 1) (P0 + fidx fr + 2) HM2 S2 ltac:(lia)) as RD2.
  pose proof (MEMI_map_P SV m2 ob2 HM2) as WP.
  assert (Eob : ob' = arr_set ob2 (fout + 2) (arr_get ob2 (fidx fr + 1 + 1))).
  { subst ob' ob2 ob1. cbn [cblit_bk]. rewrite !fidx_succ. f_equal. lia. }
  rewrite Eob. clear Eob.
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc].
  - symex DPImg.psegs cfg5 8%nat [true] [RVal (EVar 35%nat)]
      [(1, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat)); (26, EVar 36%nat); (28, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^17)] NoRegions
      [P0 + fidx fr; P0; fout; arr_get ob2 (fidx fr + 1 + 1); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrP.f_inflate_fast + 0x430)) : word) m2 s6p_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: try brc.
    pose proof (MEMI_cp1 C SV m2 ob2 (fout + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fout + 2) with (P0 + (fout + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [1; 7; 14; 21; 25; 26]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6P_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (1%bv : reg) as C1. symex_reg HR3 (25%bv : reg) as C25. symex_reg HR3 (14%bv : reg) as C14.
    symex_reg HR3 (7%bv : reg) as C7. symex_reg HR3 (26%bv : reg) as C26.
    split; [rewrite C1; f_equal; rewrite fidx_add; cbn; lia|]. split; [rewrite C25; f_equal; rewrite fidx_add; cbn; lia|].
    split; [rewrite C14; f_equal; lia|]. split; [rewrite C7; f_equal; lia|].
    split; [rewrite C26; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
  - symex DPImg.psegs cfg5 8%nat [false] [RVal (EVar 35%nat)]
      [(1, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat)); (26, EVar 36%nat); (28, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^17)] NoRegions
      [P0 + fidx fr; P0; fout; arr_get ob2 (fidx fr + 1 + 1); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrP.f_inflate_fast + 0x430)) : word) m2 s6p_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: try brc.
    pose proof (MEMI_cp1 C SV m2 ob2 (fout + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fout + 2) with (P0 + (fout + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [1; 7; 14; 21; 25; 26]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6P_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (1%bv : reg) as C1. symex_reg HR3 (25%bv : reg) as C25. symex_reg HR3 (14%bv : reg) as C14.
    symex_reg HR3 (7%bv : reg) as C7. symex_reg HR3 (26%bv : reg) as C26.
    split; [rewrite C1; f_equal; rewrite fidx_add; cbn; lia|]. split; [rewrite C25; f_equal; rewrite fidx_add; cbn; lia|].
    split; [rewrite C14; f_equal; lia|]. split; [rewrite C7; f_equal; lia|].
    split; [rewrite C26; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
Qed.

Lemma w3_loop_bk : forall k SV m ob fr fout rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 1 = zw (P0 + fidx fr) -> getr regs 14 = zw (P0 + fout) -> getr regs 26 = zw (3 * Z.of_nat k + rem) ->
  (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 0 <= fout -> fout + 3 * Z.of_nat k <= ON ->
  srcb_ok ON fout fr (3 * Z.of_nat k) ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x420)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x450)) : word) m' s6p_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk fr ob fout (3 * k))
   /\ getr R 1 = zw (P0 + fidx (fr_add fr (3 * k))) /\ getr R 25 = zw (P0 + fidx (fr_add fr (3 * k)))
   /\ getr R 14 = zw (P0 + (fout + 3 * Z.of_nat k)) /\ getr R 7 = zw (P0 + (fout + 3 * Z.of_nat k)) /\ getr R 26 = zw rem
   /\ (forall q, reg_in q [1; 7; 14; 21; 25; 26]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob fr fout rem regs HK HM H1 H14 H26 Hk Hrem Hlen Hfout HfoutN Hsrc; [lia|].
  assert (Hs3 : srcb_ok ON fout fr 3) by (destruct fr; cbn in Hsrc |- *; lia).
  destruct (w3_trip_bk SV m ob fr fout (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H1 H14 H26 ltac:(lia) Hfout ltac:(lia) Hs3)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A1 & A25 & A14 & A7 & A26 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [exact A1|]. split; [exact A25|]. split; [rewrite A14; f_equal; lia|]. split; [rewrite A7; f_equal; lia|].
    split; [rewrite A26; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH SV m1 (cblit_bk fr ob fout 3) (fr_add fr 3) (fout + 3) rem R1 HK1 HM1
                 A1 A14 ltac:(rewrite A26; f_equal; lia) ltac:(lia) Hrem ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B1 & B25 & B14 & B7 & B26 & Hfr2).
    { pose proof (srcb_ok_adv ON fout fr (3 * Z.of_nat (Datatypes.S (Datatypes.S k'))) 3 Hsrc ltac:(lia)) as H.
      replace (3 * Z.of_nat (Datatypes.S (Datatypes.S k')) - Z.of_nat 3) with (3 * Z.of_nat (Datatypes.S k')) in H by lia.
      replace (fout + Z.of_nat 3) with (fout + 3) in H by lia. exact H. }
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_bk_add;
            replace (fout + Z.of_nat 3) with (fout + 3) by lia; exact HM2|].
    assert (EFR : fr_add fr (3 * Datatypes.S (Datatypes.S k')) = fr_add (fr_add fr 3) (3 * Datatypes.S k')).
    { replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia. apply fr_add_add. }
    rewrite EFR. split; [exact B1|]. split; [exact B25|].
    split; [rewrite B14; f_equal; lia|]. split; [rewrite B7; f_equal; lia|]. split; [exact B26|].
    fr_chain2 Hfr2 Hfr1.
Qed.

(* the 1- or 2-byte tail *)
Lemma w3_tdc_bk : forall SV m ob fr fout rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 25 = zw (P0 + fidx fr) -> getr regs 7 = zw (P0 + fout) -> getr regs 26 = zw rem ->
  1 <= rem <= 2 -> 0 <= fout -> fout + rem <= ON -> srcb_ok ON fout fr rem ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x454)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk fr ob fout (Z.to_nat rem))
   /\ getr R 14 = zw (P0 + (fout + rem))
   /\ (forall q, reg_in q [14; 21]%bv = false -> getr R q = getr regs q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBk5p ()) [] "#0F6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1S1ApB1!tl$Bg004Zg02SRQ12Q!ti$5iQ!tP$6US1C!tG$!t?&DO1S1EQ1>O2S1Fg007:S1Gp,2spp,2ZPp,1Sp,2I0p,2P!s'%g008Fp,1sp,1cp,1rO3S1Hg009PS1Ip,1s!us$:lS1J!s4+<IS1Kp,3LFXp,3DFXp,1Sg00=W!sI%O4S1LQ!sI8?3!sI,Mf0O<g00@PS1Ng00AZS1Op,3mem!u&$g00Bb!ui%D5p,1cO1O2S1P!uB/P0f7f6f5O:g00EPS1QQ!vx$EjS1Rf2g00FlS1SQ1Eg00GOS1TQ!vR&6!s/$!vX&UO1S1V!s2%Wg00GmS1Xg02GGS1YQ1EQ1WO2dO3S1ZO2g00HIS1[g00INS1\!vg&2TlS1]f5O1O2O1O3Q!tZ$Q1Rf3Q!tP$Q!tK&!tE,^O1S1_Q1XQ!t4&_!t4&`O2Q1[Q!t&&f5!sx34!sx-!u?%!u8$a!s}%b!sx-b!sx$!su$!ti$3g00IkS1cg00JFS1d!sj$7O1f6O2Q1df6!s{'!tr&eO2!s?$g00K[S1ff8!s5$Q1\f9!s2%PO2g02V3S1gQ1Pf:f;f9O4f8Q!z:BQ1HQ!yz'Q!yu'Q1LQ1Mf9O<Q1c!ug,:!ug'eQ1XO3S1h!uI$!t-$!v9%!sS7!u?%!{}$iO1!s`&j!s`'ZP!s`@V!sX+k!sX&1S!sW@CQ!x?%l!s_+m!x5-I0g00`HQ1H!y7%S1n!sr>:!sj+o!xy0g00a_!sj-p!uqAiO1!so+q!so3c5!so-r!uOA6!uR&s!sw-t!sw$g00dK!so%1S1u!t^Al!se-v!se'ec!se+w!tTAlO1S1xO1S1y!sk&z!sk'g;!sk$S1{O1S1|!sn>9!tP+}!xx'P0!xGC8O1S1~!s`'20!vj&LO1S2!z=B~!uj,22!s^&MO1S23!s^AC!zx%24!sf-5!ue'hSS26g00i1S27g00j9S28g00jeS29!}r$!|i+O3Q!s9&!xX$2:!u`@!t=0;!t}%26Q27Q28!sn'!}c+!t%3<!vcA~O1S2=!t++>!zO,1S!ul'!#7@'!s%2aO1!s$6!tD$?!vfAV!uG-@!tA'!{m-kCg00ZRS2AQ1{!s[$!uF&O2!s4/S2B!t6>D!t1+C!vR&!v6&1S2D!s^>U!s^+E!ti&TQ1sO1S2FO1S2GO3!uN<!}A$S2H!sf&I!sf&eO1S2JO3O2!s$Cg00MmS2KQ1FQ1FQ2KQ1B!s%$cg00TCS2LQ1Og00UGS2Mp,2fxf=!tQ$=!ws-C!~}'6!s/'!s512=O1S2N!w~1S2O!s51P!u;&QfBg00VIS2RO5Q!tD'1!tD4!s%2C!tY0!t<3!t91S!t9&Tf0Q2RO5S2U!wf&!#:L\1O<S2V!sk$NQ!#@R/Q!#@=3Cf0g02WDS2Wf@fAf?g01gaS2Xf>O1O4O:!yB0!uq%EQ2F!u,&YO2S2Z!#7o,Q1\f?f>!xA$1O3Q14Q1EO1S2[Q1Qg00WUS2\g00ZoS2]f0g00\7S2^Q2[Q2YQ!s/%!}\0i!vF%_!t?$g00\WS2`Q2[O1S2aO3O3S2b!yS$]7S2cO3S2d!t~,3f1O2S2eQ1Rf?f1O2O3!#FI$i201qpB1120!z>'i212m'pB0121O2i221R!s3$2O2f9!sy,<Q!#>'?=Q!#=h?=Q!#=U>=Q!#=:$n!s>5oO2Q!#<M3=Q!#<5$r!s>5tO2Q!#;E3=Q!#;,$w!s>5zO2Q!#:F3=Q!#:3?=Q20O2Q2!s>62O2Q!#9H3=Q25O2Q!#8A3=Q2;O2Q!#7V3=Q2>O2Q!#6P3=Q2@O2Q!#5X3=Q2CO2Q!#583=Q2EO2Q!#4m0=Q2IO2Q!#4JH!su0>!xQA>!xQ@>!xQ:>!xQ:>!xQ:>!xQ:>!xQ:>!xQ:>!xQA>!xQ:>!xQ:>!xQ:>!xQ:>!xQ:>!xQ:>!xQ:>!xQ7>!xQMQ!#9n6Q2LQ1O!#8F'AQ2QfFQ!#8Z$!#7L%!#6eJGf0Q2WfDfEfCQ2XfB!#6[2!#6C3CfB!ti$1O3Q2[Q!#5+'!#4{$C!#5/$f!#4~&!#4y0!#4s&!#4n'0!v3,@!z|AA!z|@A!z|:A!z|:A!z|:A!z|:A!z|:A!z|:A!z|AA!z|:A!z|:A!z|:A!z|:A!z|:A!z|:A!z|:A!z|7A!z|N!ss/B!x0@B!x0:B!x0:B!x0:B!x0:B!x0:B!x0:B!x0AB!x0:B!x0:B!x0:B!x0:B!x0:B!x0:B!x0:B!x07B!x0K!#4+FEQ2QfJ!#4+XK!#4+$HfIfGQ2XfF!#4+CGfF!ti$!#4+8G!#4+$g!#4+TD!z[@E!z[:E!z[:E!z[:E!z[:E!z[:E!z[:E!z[AE!z[:E!z[:E!z[:E!z[:E!z[:E!z[:E!z[:E!z[7E!z[L!sq/F!wh:F!wh:F!wh:F!wh:F!wh:F!wh:F!whAF!wh:F!wh:F!wh:F!wh:F!wh:F!wh:F!wh:F!wh7F!whI!#3CFIQ2QfN!#3CXO!#3C$LfMfKQ2XfJ!#3CCKfJ!ti$!#3C8K!#NF-!#3@LH!z8:I!z8:I!z8:I!z8:I!z8:I!z8:I!z8AI!z8:I!z8:I!z8:I!z8:I!z8:I!z8:I!z8:I!z87I!z8J!so/J!wN:J!wN:J!wN:J!wN:J!wN:J!wNAJ!wN:J!wN:J!wN:J!wN:J!wN:J!wN:J!wN:J!wN7J!wNG!~^GMQ2QfR!~^YS!~^%PfQfOQ2XfN!~^DOfN!ti$!~^9O!~^YL!yv:M!yv:M!yv:M!yv:M!yv:M!yvAM!yv:M!yv:M!yv:M!yv:M!yv:M!yv:M!yv:M!yv7M!yvH!sm/N!w4:N!w4:N!w4:N!w4:N!w4AN!w4:N!w4:N!w4:N!w4:N!w4:N!w4:N!w4:N!w47N!w4E!~&GQQ2QfV!~&YW!~&%TfUfSQ2XfR!~&DSfR!ti$!~&9S!~&YP!y\:Q!y\:Q!y\:Q!y\:Q!y\AQ!y\:Q!y\:Q!y\:Q!y\:Q!y\:Q!y\:Q!y\:Q!y\7Q!y\F!sk/R!vr:R!vr:R!vr:R!vrAR!vr:R!vr:R!vr:R!vr:R!vr:R!vr:R!vr:R!vr7R!vrC!}NGUQ2QfZ!}NY[!}N%XfYfWQ2XfV!}NDWfV!ti$!}N9W!}NYT!yB:U!yB:U!yB:U!yBAU!yB:U!yB:U!yB:U!yB:U!yB:U!yB:U!yB:U!yB7U!yBD!si/V!vX:V!vX:V!vXAV!vX:V!vX:V!vX:V!vX:V!vX:V!vX:V!vX:V!vX7V!vXA!|rGYQ2Qf^!|rY_!|r%\f]f[Q2XfZ!|rD[fZ!ti$!|r9[!#^C$h!|uUX!y':Y!y':Y!y'AY!y':Y!y':Y!y':Y!y':Y!y':Y!y':Y!y':Y!y'7Y!y'B!sg/Z!v>:Z!v>AZ!v>:Z!v>:Z!v>:Z!v>:Z!v>:Z!v>:Z!v>:Z!v>7Z!v>?!|AG]Q2Qfb!|AYc!|A%`faf_Q2Xf^!|AD_f^!ti$!|A9_!|A%i!|AU\!xi:]!xiA]!xi:]!xi:]!xi:]!xi:]!xi:]!xi:]!xi:]!xi7]!xi@!se/^!u|A^!u|:^!u|:^!u|:^!u|:^!u|:^!u|:^!u|:^!u|7^!u|=!{eGaQ2Qff!{eYg!{e%dfefcQ2Xfb!{eDcfbO!{e=c!#BtX`!xLAa!xL:a!xL:a!xL:a!xL:a!xL:a!xL:a!xL:a!xL7a!xL>!sc/b!u[:b!u[:b!u[:b!u[:b!u[:b!u[:b!u[:b!u[7b!u[;!{#GeQ2Qfj!{#Yk!{#%hfifgQ2Xff!{#DgffO!{#=g!{#Yd!x':e!x':e!x':e!x':e!x':e!x':e!x':e!x'7e!x'<!sa/f!uA:f!uA:f!uA:f!uA:f!uA:f!uA:f!uA7f!uA9!zDGiQ2Qfn!zDYo!zD%lfmfkQ2Xfj!zDDkfj!zD>k!zDYh!wi:i!wi:i!wi:i!wi:i!wi:i!wi:i!wi7i!wi:!s_/j!u#:j!u#:j!u#:j!u#:j!u#:j!u#7j!u#7!yhGmQ2Qfr!yhYs!yh%pfqfoQ2Xfn!yhDofn!yh>o!yhYl!wO:m!wO:m!wO:m!wO:m!wO:m!wO7m!wO8!s]/n!te:n!te:n!te:n!te:n!te7n!te5!y4GqQ2Qfv!y4Yw!y4%tfufsQ2Xfr!y4Dsfr!y4>s!y4Yp!w5:q!w5:q!w5:q!w5:q!w57q!w56!s[/r!tK:r!tK:r!tK:r!tK7r!tK3!xXGuQ2Qfz!xXY{!xX%xfyfwQ2Xfv!xXDwfv!xX>w!xXYt!vs:u!vs:u!vs:u!vs7u!vs4!sY/v!t1:v!t1:v!t17v!t11!w|GyQ2Qf~!w|Xp+01@!x#%|f}f{Q2Xfz!x#D{fz!x#>{!x#Yx!v\:y!v\:y!v\7y!v\2!sW/z!so:z!so7z!so/!wKG}Q2Qp+01C!wN\D!wN$p+01Ap+01B!wb$Q2Xf~!wWC!x4%~!wZ=!sG%!w]X|!vT:}!vT7}!vT0!sU/~!sU7~!sU,!w%F!v3$!w+&G!w+\H!w++Ep+01F!w@$Q2X!x&$!w/GD!sP%!w2@D!w2X!xi$!vF6!uo&!vI'g02XOS2jQ1P!u=2g00OgS2kfyg01@SS2lQ1e!$eR&xO1S2mO1S2nO2S2og00JbS2pQ1fQ1eO2S2qQ1dQ1fQ2nO2Q!s?$g00K>S2rQ1e!s<$S2sO2!uL+000S2t!s[&!si%ug01A;S2vg01AWS2w!s`%f1O3pB0000i232Ha!us$3S2xQ2uQ2v!tF'!t'/!sF$yQ!u9,;O1S2zO2S2{Q!ty,z!ty'Q!tt&!sH$|!tt3}!t7&!t_&z!t_,!tY'~!tY1|!tY230!tY'yO2S31!tQ,1y!tQ2!sH%2!tQ233!tQ01y!tQ434!tQ0!sh0!sF$5p-0Q12Q2`g01B;S36O1Q10Q36O1g01BgS37Q12f1O2S38g01CES39Q12!sE$CcS3:g01DGS3;!s;'E2S3<g01EQS3=Q3=g01F1S3>g01ImS3?Q!sQ&Q3<Q!sG$Q!sB$FQS3@!sB:G5S3AQ12g01HjS3BQ1!$uB,S3Cg01JQS3Dg01G`S3E!sF$7O2S3FO4g01IMS3GO7S3Hg01K8S3I!t77f3O6O7g00_fS3JQ3=O1Q!t}9Q!tx9Q!ts$Q!tn&fO2S3KQ3DQ3KO4Q3GO7!s^BKg01OaS3LQ3F!sX&S3MO7O8g01L!tX->O2S3Ng01Laf0f2g00MSS3OQ2\g01MSS3PO2S3QQ1Q!s9%N3f0f2O2Q3PO3dg01N_!tq%f1O3O4S3Ri244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y}$7i284__p!s4%8!yh&1cQ!%0|,0O!yZ$!s<'f!v=$!{I%!yr%S!zX07!s+$8f0Q1dp+01K!~j$!s0$p+01DO3i297__arith!ta$9i2:7__sat32!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?Q2oQ2tQ2xQ2yQ2{Q2}Q2~Q30Q31Q33Q34Q35!%:X$!|d%Q!|_2\0S3T!x[$!|e$2O2S3Uf1!s5&3O2S3VO4Q!|q&Q3:!z=Tg01K\S3W!t3$FQ!{s&6!|;+XO3S3Y!zU$!sA%C!sA+Z!z3+[Q!{g+[O8Q3NQ3R!y1%!x}%!xt%!xl'@4__x!#9t$@i2A4__x3!s4$A!v%,!%6A$0!x[%\!zK$!s9%1!u{%]f3!xp6@!s+$Af0!#:7%!xl$Lp+01BO!tY%9!x[%!xP%!xE%!x:%!x/%!w|%O8!z7-]g02YbS3^p+01FQ2kO2O1S3_!zN%3_Q1PO!%#U$S8S3`!#>>0!%>v$!#>?2Jp+01Ip+01H!#<G$1]p+01G!{_$=!tJ+g00QeS3aQ1!{1$H!sM,O3S3b!tO&b!$~w,<O1O1S3cO1S3d!#ET'!#7r$!sm'I!sm&H!sm%e!sm&eQ3d!#E=G!tY%!#A:$M!#A:[N!#A:'!wj,J!#A:%I!#A:F!vb%!#A:@J!#A:P!vF1K!vF&JO1!#HO$p!sB,L!sB&K!tJ$3d!xm$L9S3fp+01O!uW$!v>%!sN%LO1!u5,!s8'O2S3gp+01Gf5Q3O!}7$gO2O8!wB$0Q1@O1S3hQ3h!v$'?Q3hO1S3ig00NGS3jQ!t:%O!v=0!t-$M!%1M$g00OHS3kQ2kO1O4g00PFQ3hf0O2S3l!#Cg%2g00PhS3mf0O1!u[,N!sq-3O3O2i2B2bs!vP$B!%%Y$WS3n!{WGP!v51HO;Q1>!zZ%!sJ$g00^cS3oQ1=!ti%p!w7&p!uM,!|t$O2S3qg00_MS3r!u3$Ap+01Qf1O1Q3J!vR&sO3O1!xd%i2C1x!xi$Cg02Zn!wB$!#>K+g02[NS3t!u~%!sC13S3uQ3rQ3uO1O2Q!sK/M!sK/v!sK$vO1!|KJO!|K&T!|K\U!|K+!{M$S!uy$!|K&P!|KG!tN$P!|KAQ!#J_S!yL'!v9,wg01=oS3xQ!#B`+!s1$!#Ju,O!%0n&b!%1z$3yO2S3zQ1[f!#z{+!#>X+1O2Q1df1Q!%HI$S3{!#8g$!v#$!#8v$PO2Q1g!#8Q%T!vO%3O4!weJU!we&Z!we\[!we+!wX$Yp+01WQ2Xf6!wbGWf6!w_A!$BkMi2D4Hsrc!sL$Di2E6HfoutN!s6$Ei2F4Hrem!s4$Fi2G3H26!s3$Gi2H3!s@$012H!wu0NQ3yO2!u,$!xV&1S3|!wm3!#H=-}!s>0eO2S3~!#=e&p+01R!sS,!x&2!{?$T!sE+4g00mZS40g00n;S41g00oDS42!#5]%Wg010KS43!s|$g011PS44Q12Q2^!z4$!#5x/U!tl$45!sC%!s@%!s1%!}R%!sY$!#5c'V!s\-3Q2`Q12!#5m%3O3g011mS46!s0$35S47g0149S48O4S49O3S4:g015>S4;g017PS4<Q3k!s%~!#8@&1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\Q1f!ty'Q!v1/!sE%]O1S4^O1S4_O1S4`O4S4aQ2^Q41g018YS4bQ3Pg019bS4cg01<fS4d!zV-4eQ4d!%Cz$4fO4S4gQ2`Q41O1O3S4hQ!#4F$45!y9$KQ!#<Z-3iQ!#<M'YQ1[!#9W$!#<6&Q!#<&+Q!#;}2X!y@&W!t4%iO3!}F&BO2i2I1z!s3$If8Q1\!tJ$fO2g01>MS4jQ45O1O6!t[?X!#38$g01>nS4kQ!{T%SQ!{O=V!|h$!{L7U!{L3W!sY-!{L4Q46O3Q47Q!{=%lQ4\O!#Qn$!v9B4kQ4lQ4`O2!v&/eQ!}o,Q49Q4aO4eQ40Q41Q4:Q!wr,!#MZG!#MQ5NS4m!#Lc%!#W$&2MES4n!#TQUCg01HCS4o!#T\&eO2S4p!#Lo%O6!#La:!v#&!#5T,3g02MiS4q!#7f$f0!#K]LQ!#A%%2!vp$9Q4eO!s1+f!v{$1!vs4gO4eg01SAS4r!vx%O2O6O6g01SbS4s!sS/!|h$Q4aQ4hO3O4S4teQ4tg01TjS4u!sB$!t''XQ4lO3!sX'g!sa,!|n-vO3S4wf0O4Q!t6+X!xx$wO4S4xeQ4xg01V9S4y!#9Y/T!#>P&W!#>P$4zO2S4{!#Fc4W!#7i$|O!$2h1!sk0!%Hx$S4}O2S4~!sk-!{O%!{G$S50!sf53yO2S51Q3|O3S52!sG52IO2S53Q2JO3S54Q2vO2S55O2S56!#V|$QQ4yQ50Q56p+01P!s4$2Q55f5!s1$4Q2vfAQ1XO4!s$%!t2,!ue%!~>+T!~>04|!~,8V!sE'i!}qA57!}q$!vT1!v9%4kQ57g016GS58Q4<Q4]!#7A$4^!w2$59!s^351!s^+!zO$!sD23!sD-fO2S5:!#3a$v!#@A&S5;eQ5;eg01VTS5<Q57p!#<o'1!#WG$W]S5=O2S5>g01XfS5?Q12Q5=Q1WQ4\O4S5@Q2^Q5>Q!s@,_Q59O4S5A!s@4bQ4eO4!s=32HQ4fO4Q2`Q5>O1S5BO3S5C!v^%S5DO3S5EeQ5EQ4y!#@z&f!zN2X!vB%FO2S5GQ2pQ5FQ2sO2S5H!#T9%!s^&!s[$O2S5IQ2p!x4&!sN$JO2S5K!sQ0!{N$2S5LQ2p!}a%2|O2S5MO2S5N!sQ/!#7n+Y!t_-3S5OO2S5P!t_$OQ3dO2S5QO2S5R!zq&SO2S5TO2!zS$GQ5H!#6qF!#`F&!zS$36g01YFS5Ug01Z2S5V!x$%Z[S5W!zR$!x-$XQ!s?$Q!s:%!#9&&!s6'2kO2S5YO3S5ZO3S5[g01[DS5\O!#^Y'O3S5]!#83&Q!#^Y%Uf1Q!#89%O4S5^!#^MC!#e{V!#ep$X!#^1&5_Q!#g<94O6O7S5`!#^Q+!tT:M!sH,!tHFY!tH+aO8S5b!#_MB!#_E$!s+$8S5c!wt,!yD'f!zj$df!}:$eQ3S!{9+f!#b8$5f!#_H&S5g!#_Q98S5hf0Q2p!z/&_O1!#I:%!s5'!{D$fHp,3HP0O5!#;4M!zBP12Q!y/5!s+/Vf3!y;/if2!s5,!yV1j!yV[!x~95O6S5k!xRBXQ3L!#e7&9O2S5l!#?A&7S5m!yaD!t&@!#fY&5lO3Q3Lg01PHS5nQ12Q4pQ15Q2m!|g%o!yy+p!zYJYQ3LQ!s^+O8S5q!zVNA!z\'r!x601cf3Q2p!#fh$O2S5s!yv$\f1f3O2!#6#%tQ2pQ5!#wW$S5u!zf'v!#g9:!zl'w!#`w'!z`+O2Q1P!zo91O6!zoMO4Q4yQ5KQ5T!s/$IQ5J!#lnJ!#F=1Q38!zCD!#3EP!#s#'5x!whC!t^$pQ1ff0O2Q5d!vq/f!%fq&!~+$2!v;MS5y!#orQ^Q36Q5U!#9$/4>O2S5zQ5[O3Q!#8f2{!~]>5i!~]/!s20!sU'!s8&f3Q3UO4O4S5|!#9?}!~I%:O2S5}!wa+~!saA5}!#3+,^O2S60!#3+'!#3%h60O3!~10!yzJF!~f361!~fO!xd,!#:;'2O2S62Q2pf2f1O2!#g5%]!~N$!s<$Q!$+62!~R5f0!#:4/!~71!#:$M!~7&NQ5S!s/$LQ5Mp+01N!{8N!#:;@U!#:+/!#:8:63!#x7^!xT,3CO3S64Q3DQ!#9^'!yV`5l!xn$!#9I,1;!}J$65!y^V!s[+O8S66!y^I!yU'!#y+$!#b/+f1O2S67!yH&|O2S68Q68!#8}%69!yQ5!#y2'^f;p,3HON!#y0O!yA%RQ2v!s/$PQ5Qf=f<O4!#OL2!#x2'1\lS6:!#ON%U!#ON/5F!#ON7W!sE'O!#ON@6;Q4[O2S6<!|M%6<!|C$!#KQ0Q6:Q6;Q4]O2S6=!sO&=!sO>^O2S6>!sO&>!vs$!sO9_O2S6?!sO&?Q!#z/%!#O`,6@eQ6@eg01^1S6AQ6;!#O[&3Q1!sG$BQ5?!s4%Q4[Q2s!#Nu$!s=0]!s=9^Q2|!s=6_Q3dO4S6CQ2`Q6BO1S6D!v['S6EO2S6FeQ6FQ1XQ2veQ2veS6Gg01_;S6H!wk&V!#_S=YO!z0$I!x#8XQ!#_V1Z!s\-3S6J!x>BKQ6DO2S6LeQ6LQ4yg01`ES6M!#YS%\!tn&W!tn>Z!tn%N!tn8Y!tn3[!s\-3S6!z-CPQ5?g01aNS6!$2h%bUS6RQ!#fg$!#rv+6SQ2cO4S6TO4S6UQ1cQ!u;-!sm$Q!sh$Q6RQ59!sc2V!sc&WO4S6X!sc?VQ3PO4S6YO4S6Z!#RK$6[O2!#fw%6NQ!#9i-0O2S6\!#3J$!vT2[!vT%]!#nh,!$;o%TQ1<O1S6!{|$_!#q:'IQ4y!{t'NO2S6`!s~&6!#uv+2Q6_O2!#9:G5cQ!#M~0a!#M~0a!#F5&J!#M~TS6a!tR<!$>n$!uS%b!$>n+6^O!$>n&6_!$>c16c!$>c/6^!$>c36d!$>c/!sh0!sF$e!#OIF!#NeD!#MND!#LVK!#<$$Y!#<$%fQ3D!#;4,=O3S6g!#CK&6hO8S6i!#LuU6j!ub1sQ5!$Ep$\Q5!{g,2S6k!vR-S6l!#LaA6m!#La1c!#La0c!yR'L!#LaTi2J!$:N%8!s7$Ji2K!s7&!sf%KO4!{\'fO2Q4jQ6NO1O6!#8{+1\Q4kQ6PQ4\O2S6n!#mg$!#=a%Q6n!|=2O2eg01c\S6oQ6PQ6SO2eQ2\p-0g01dbS6p!~['TO3S6qg01e?S6r!#3#,g01fDS6s!sO0tO4Q!sy&tO2n010!s#$20101eQ6UeQ4yQ6XQ6[!#3C%!#gk,YO2S6u!#3R%!#3H2!#6=$2S6v!u@4S6w!#333uO2S6x!ut'u!sZ2S6y!#EJX!#^SD5_!{r+!#\KJS6z!t8'dQ!#[i6S6{f!uw$`!v%+W!#4O%!#B2MS6|!uk<6bQ6cQ6dQ!#3;0!#38Y!~cGX!~c&}!#Ge/S6~!v]+!~[Q!ty,!xb$f!$%q-70f2O2S71Q!~D=!#F-'b!}|%?!#LNT!s+$J!s+$KS72!}i&u!$Jq$73!}l$uO1S74!}o859O2S7!#zg$S76!}r+75!{X577e!|u'V!}p+Q!}k,WO3S78Q!}f0Q!}a,!sE$9!}a+79!}a6X!}a%ZQ2v!#=~&!}R+w!u5-!w+,:Q!$L#&faS7;!tI&]!$3H%Q2XQ2A!#wi+fO2O1S7<O4Q3P!$`2$!}|-cQ6xQ6y!#G8$!t$'Q!s{+\Q1[!vk$!#{w-PO3S7=!#>I=!{LD!#X{2zQ5Z!#Xp'!#Y?7?O2S7>!s:'XQ5YO3S7?!#YM3O3S7@!|QN!{n-!#3oD!#=,E!#^;D!#Yz85aQ6hO7O8O8O8S7A!}IY71Q6!#@x$\f2f4!#b\&7B!#^_%3O2S7C!{z/f4f5O2S7D!{m,D!z&/E!{p&!#W`1000S7F!~BM+01Y!~G%!#6N%7!~MYQ4yQ7:Q7=!$&CVQ!$&>1!#^7GC!#60&7G!$%k;7:!$%MNS7Hg01hAS7I!#3<+u!$2v'6|Q72g01iQg01j<S7J!sA+!#t/+3}g01jVS7K!#P8%7Jg01k;S7LQ1dg01k[!s\+!~h'!$HA$!xJ-M!sI47MO<!vx~!vx'C!vx0!vu<3}!vuOO4S7N!$H5'Q6vQ!$G|/Q6vQ7L!$8w,7O!#U,$f>f1g01l=S7P!|$'!#AA+[O2S7QQ!$Hy$!vT$RO2S7SQ2pQ7R!|>$QQ7OO2S7TO2S7U!#6H%!sG1!w;-V!#9N$Wg01ldS7XQ7SQ7U!sW42f!#KE$C!sb+1S7YO2S7ZO2g01mMS7[Q7SO1Q7K!#6T&p!s^/!s4$!y1$[!#n\$0O2O1i2L1y!sH$L!sN%S7\Q7RQ7R!y6&!uV%]Q7TQ7Zg01mkS7^!#3h+!s%,\!ts0!s19\!sS&!t%$g01n!$2|$2g01o4!#p1$0O2O4O2i2M1!$B]$Mi2N1n!s1$NS7_!v~$Q!tk'QO2Q7OQ7Yg01oX!{b&!u]&LQ7L!tW;3!sg'Lf0O!$D_&C!{f8S7`OBO<O6f0O4Q7W!#luP!#:{7!#:F,!sB17>!#;?-!#:b-a!#eU>!$^`,4O2f4!#eV,4!#en;3VO4S7b!#m:w!#wY'}O3S7c!$#a/!#y@G!sg$7c!#F&$7d!#m='S7e!#m@e5}!t#&f!th$Z!#gjI5~!#=LB!#gDC!u~X3FQ3ZO3!u{+O8S7gO8!#>QNi2O4__x4!s4$!#8F$!s%+!#59%f0!#>M$hf1!#na$1Q1\Q7h!#4[-i!#4[$j!sX&4!sB,f3!#>o%ff5!#d}%df3!#?Y$pf!~:$3f5!#6`$!#>n&k!#oe@!s+$O!#N?$cQ1P!#6s%9O2S7l!#?/$7f@!#QV$!#>}Mi2P3Hx!#9?$PO2i2Q2Hx!v6$Q!~d%O8O4O4Q73Q!#JO&77!#G4=76O1Q!#Gu/e!#Iv2VO4!#JI4YO3S7m!#JI;!sE$n!#JI+n!#JI5Ze!#k\'g020=S7o!ss/!#h[$!sv$O2S7pQ6TQ2^Q7pQ6W!s/'YQ2`Q7pO1S7q!#gm%7rO4S7seQ7sg021GS7tp,2fxQ1Og022TS7uQ4AQ2^Q2\Q3PQ2`Q2\O1O3S7v!tB$?Q5=O1g023]Q4`O1Q2`!s;'!sM%wQ5DQ6EQ7rp!#g|,6]!#fS7Z!#fS2\!#c[,!$Hs3S7xQ46!#fQ$Q2P!&gA%2P!&{:&=Q2P!&|4$7y!#M<$2Rg024cS7zQ4dQ2SO1S7{Q2^Q5=Q4<!#8^$!s4+!#>m,|!s<,4=O1S7}!s7->O1S7~!s7-?O1S80!s7-@O1S8!t$-4AO1S82!s7&59!s@-CO1S83!s7-DO1S84!s7-EO1S85!s7-FO1S86!s7-GO1S87!s7-HO1S88!t='8Q5!$Gv%!sH,JO1S8!tV/KO1S8:!s7-LO1S8;!s7-MO1S8<!s7-NO1S8=!s7-OO1S8>!s7-PO1S8?!s7-QO1S8@!s7-RO1S8A!s7-SO1S8B!s7'\!s/'e!sI-VO1S8C!s7'f!s@-X!x=/4Y!s40Z!zj%!zg$!yd%8D!s,%E!yv'!s$QS8FQ2^g025mS8Gg0274S8H!#m%%!$UO'`!$BU$8!$o?$8IQ3kQ4_O1S8JQ!#r_2!$\e$6!s%~!s%k3cO1!s$QS8K!sKE!s$?S8!zP$M!#ve7!s=8^Q1TQ!tE$!sB'6C!sK32k!w:&8L!t3%N!so5!x:'!sB74=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=%!$#'+!s$cS8O!t3$QQ6S!s/'V!s/-`Q6Q!#5=$P!sU%QQ2`!#@5%6QO2O1S8RQ8!#@K&!s%%5=Q12O2S8SQ13O2S8TQ5=O2S8UQ5?Q!s4$!s/$SQ13Q5?!sV%!#}L$O4!#c0,!#6h'UO1S8VO3S8WO9S8XQ4wQ3OQ11g028;S8YQ10!$Zf$2S8Z!t&$!s9+Q!sU$O4S8[O2Q1QQ8Zg029ES8\Q1OQ!#AS$3PQ7vQ7wg02:GS8]Q2P!#A&$g02;TS8^Q12Q7xO2Q7rO5Q!$[|&8Q8[O3dQ3Qg02<4S8_Q14f0O1Q14f1O1Q1!$VW$4f2O1f1f0!$bI+of3!%3y$o!&|T$O3S8`!#H%$!sI,!%2s$!s/$0O2!sc&4f3O1!sA$!$pb%S8aQ8`!sB&4O1!t$$!sB&g02<Rf2!tJ%f0n20!#Ek&12!s-%0i2R2b!#SX$Ri2S2b!%4W$S!#Tq%8bQ!uM48apB112R!s+$S!s+$NS8cf0Q1=Q2QQ1[Q2PO1S8d!#Tf%2P!wB%!uM$!sK%O!s1'8dO2O3dO4i2T1HpB212TS8ef4f3!u/&L!$ua+1cg02=6S8f!$,S%Y!$,S=\!y#%gQ!#E~6[Q!#E~1]!s\-!$gsA8hg02><S8iQ8XO1S8j!xI%cQ2[!#K;%!'&|$2?AS8kg02@JS8lQ5Dg02ASS8mO2Q8jO2O2Q2cO3S8n!$`:'!xc%S8o!$`F%[!$v=-i2U1r!w6$U!v%%BWS8p!#Jc%^Q8hQ8XO4!$xs4YQ!#Ge$!&2Z&!%MX%0!$^+%!uF$C\S8q!uF&r!%&k$2D_S8sQ8h!sb$g02EgS8t!sJ&uO3!st$!%TG&!yF$!%SF/1cQ!wn+Z!wn>]!wn%v!wn8\!wn3^!s\-!#Jn48w!wq2xQ!wd0!w0+!w#+\!$z>3U!u0$!vu'_Q8x!vu:Z!$|j%_!vu:xQ!vh%Q8sQ8x!ss&!vV9!$~+I\!t@&a!si$S8y!$~/Vb!$~/'_p+01`!vt%2X!#c2,8z!$~8D^!#VM+!$~>>^!{6%{!%&zL!yP1\!yP>!$Rm$!yM7^!yM3`!sY-!~=C|!yJ=8{O3S8}!yD<aQ8|!yD/8y!y,5|!y,/|!s\&!y,3!uz0]!uz>`!uz<_!uz3a!sY-!uzC~Q8jf1!uz5!xF+_!|FBbQ8~!|F:]!{+&b!|F1!$ka&8~!v?/~!ss&!v?1!|>J`!t8&e!|>%90!|>Wf!|>+cp+0!%HA$bQ!|1Gb!|1Ib!|1$91!|1L!y/+_!y/>b!y/<a!y/3c!sY-!y/B92Q8jf3!y/51Rf6!u>%3Q!uA2!y/1e!u2&`!u2>c!u2<b!u23d!sY-!u2C4!zO/90!z8+4!z8&94!z8-94!t|%!z83!un57!un%5!x=&c!|$B!x''a!uw>d!uw<c!uw3e!sY-!uwC6!}H:a!|6&f!}H15!v6'6!v6/6!sP%!v60!}FJd!t6&i!}F&7!}FWj!}F+gp+01h!t]&!}FFf!}FIff!%>JN!x{29!x{%8!sr&e!s5%9!x~>i!x~&d!x~>g!x~<f!x~3h!sY-!x~C:!{w07!xg+8!xg':!xg/:!t|%!xg1!u@/j!u@&e!u@>h!u@<g!u@3i!sY-!u@C;!{@:e!z0&j!{@19!uW';!uW/;!sP%!uW-!{>Jh!t4&m!{>&<!{>Wn!{>+kp+01l!t[&!{>Fj!{>Ij!{>P!xD+l!xD&g!xD>j!xD<i!xD3k!sY-!xDC=!z^0<!x,+<Q!%,E-h!tg>k!tg<j!tg3l!sY-!tgC>!yM/>p!xi$!yM0!y83i!y8&!&8T$S9?!uB+=Q1[!#o/$9@g00XRS9A!sP%!xV$Q!$-M,kO!%9x&g00YUS9B!$2{+!u<'m!u<&lO1O3S9CO2!td+S9D!$,6+!vq%!tU2!vq+i!vq>l!vq<k!sV&9C!v]BEQ7{!v]+E!ud%8I!v]>j!v]&o!v]&F!u-+>Q9@Q!vP%o!vP5lO2S9G!$Cs$9HO1Q!vQ7n!uO&!$yO$9IO2S9J!t[+!|=%ef0O1Q9Dg02FkS9K!u]$H!vA$!tz3k!tz%2!'\A%9L!tz+?!tz+20!$C6&!t_7o!t_&n!t_%MO2S9N!t_-012If0Q9GQ4jQ9G!%A{$!x?%!v7=9GO1Q!uN-Q8bQ!#ZS'TQ9@!#ZK&S!#ZK2T!#ZK'9@!#ZK%!#ZF%9O!#;?&!#w_$S!#w_,SO2dO3Q9@O3S9PQ3xQ1!ta$1>!vQ5m!vQ&2!vQ&Q!u<+Af0!vP&2Q!%:k0oO2S9R!v`921!v`%20!v`%SO2S9TO3S9U!ut&i2V1b!vh$Vf1Q2Tf0!vb+!tf-l!tf&1!tf&V!tf+@!vR$A!t:&!tg0nO2S9W!tg:!|S'o!|&$2S9XO3S9Y!td&g02GjS9Z!#9jFo!tj&4!tj&[!#9jU25!#9j&2!tl$3!uF%!#9jE21!#9j0S9\!#9m921!#9mJfAQ9Z!uh>n!uh&!{$%S9]!wT+BQ!'fA'!%<~%!'f>\B!'yd%!v]G4!v]+1!vb+0!v]4!'KS$YO2S9^!vg5!$r^,O2S9_!#=V31RfDf1O2!vm&0!vmCQ9UQ4y!~o'!|Y-!zq$U!vDiAO<S9`!vGL3!tG$!vH$0!vM'1o!vH&S9a!vK0A!vK$!#@u4o!#@u2S9b!z11f!#@x%!&Ei5S9cO2S9dO2S9eO2f0Q4yQ9`Q9eg02HDS9f!v&[p+01mf!$01$!'jf$aO3S9gQ3Qp+01cf9OA!t;$aQ9dg02[nS9h!vR%!+/8'g02]8S9ig02^HS9jg02_XS9k!%h:/2rap!+0l,!ty;p,1C!~'+2!w4-9Sp!#:=$!$@aK!$I_2!%?TE!$;,>!$}\$!$;Z,!$<pAx!$S>Cx!$}9F!t?+O7O8S9l!$};O67Q5dQ1cQ!%'f&!$Y:%1000S9m!yy-!$}%126f!w6$m!$atN!%6@}!vFFB!s2$dO2!$RT&9n!wjh9n!$X&$!%70Ff0!%wA$!w;0!$|}%!w3+!w9+f0!#<I+8!#>2%7O1O3f[f\O3!w?MOJQ9ae!}]$bQ9cg02IVS9o!#4@'!'vx,!+5d%2F!$9P$9pQ2[eS9qO2S9r!#Gl/m!#Gl<20!#Gl;o!#Gl&S!#Gl?g02J4S9sQ8FQ9q!#5i$!#G#%9!%h3,O1S9tf=Q9qO!$U[$>Q9tO2O!%ZK$>Q9rQ9tO3!#B~%!#Gg220O2S9!$lG,S9vO1!sP$QQ1>f0Q9\!#Eh%Vg02K9S9w!ub$!sq%[Q9vQ9_!$V{&>!x%%Q1[O2S9x!#47i!#3x?fQ4o!%8@,}O3S9y!$VyA!~d/S9!$mL&!#G9$1\Q3\!v,/{!%1:$7!vG$|O3!~i/S9}f!vd$7!vn$O!%?$MO8Q9^f0O6i2W1A!s:$W!#;2$f;f1g02L9S9~f1Q9gQ2bQ3Qf0O5S:0O2i2X2Hr!u4$Xi2Y2r!#OY$Y!%1F&O4O4i2Z3Hms!s}$Z!s+$T!s2%i2[4__rc!s4$[!s_$Zi2\4Hinv!s4$!$Tc%n211100001012!s/$0!t5%Ti2]3Hf!tN%]!sSE^2H!'~#$^!sRC!s+$2!sL'0!sL-12C000i2_1e!u-$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!v#%ci2d4Hsc!$JK$di2e3Hs!v$%e!tK$D!s+$E!s+$F!s+$Gp+01!$K{%!&-`+Fp+01EO:i2f3R1!sV%f!%jU$rQ3w!%fbI!#84W!%fmWF!|2$!$_w&O6!$SzC!$Rm9H!$RpF!%gm+!%;mL4o!s]-!#9>G!}c$!%;a,3Q!%hQ&Q3{!sD&2Q1e!#DR,!#9J,p+01Vf7!xK$!#9;N!t#%!s]$!t&$!$|k&e!ta'!%d|&P!%yM&!%~3%!%}m-T!%}m5U!t`%3O4!%j4'!$T=,3!&&kKW!#Y=%\Q2!%~+Y]!#c''Zp+01[p!%6G$Xf7O!%~+EYf7!#c%@Y!#c%Li2g3R2E!sK$g!s+$D!s+$!s8%F!s+$G!sS$!%}i&3z!&Qp$1cQ3~!w7$eQ!+KY'!tp&S!s8$!&&47Q1e!wF-!%5f&!wG'!%r%%!%mI&YQ57O3S:!%m=$!%mF$bQ2cQ4cQ4fQ4fO4S:!~@$!%mW%:!yD'4|!~Y$!%uj<[!%wGF6J!%t+-!s-$If:Q1\!t-$!%-\%4|!%v~B!x2&Q4kQ6;!%uYN6;!%uY>YQ57!%uY/:1Q!v+,!#>m&e!#\w'5:Q5:O3!sh3:2!sh$r!sh%!%rI$!%q4+!sI$!%qa':3O3O4S:4eQ:4Q!%r?1ZQ6;O!%r?&:2Q4vO3S:5!%r+0ZQ6;Q:5O4S:6eQ:6Q!%r#1VQ4zO2S:7Q1[Q6IO!$%t%!sI2}O2S:8!#[y1X!#R-%:9!sX53yO2S::!%q-$:;!sG52IO2S:<!sG&=!%>7$:>O2S:?!%qO$SQ4yQ:9Q:?p+01R!s4$;Q:>f!u:$!sY$fC!%qO7!uC%4kQ6K!%pT5:8!sD,!%p:4::!sb-!%#n$:@!sG0<Q!s7$!%GK,:AeQ:AeQ5<Q6K!uU&!%nx$!%oZ'!%oI7fO4Q!%n}':BO3S:CeQ:C!%$t&`Q2pQ6N!${W$:D!#tf$!%n94YO2S:E!%n9%Y!%MY$:FO2S:G!sQ/Q6OO2S:H!s{$!%mz%:!wL$J!wD&KO2S:L!%mz$6`Q:DQ!%?^=!%A2/rQ!%`D3aO1O!%:a,!%A51!%`DX:LQ!%`D'!%]CR!%\j3!%\;&!%\K5!s602Q3V!yx&!%4Je!%[`$lO2S:MQ4pO3Q3DQ!%[k'!$mO`KQ3DQ:M!sr361!$kOP!vR,!$ja$!#5'$!#`[$d!%&q&:NQ5uQ2pf3!%[+,S:O!#@$4!#Jt$!s+$A!%9a%!%[0'<p!%9f'!y$V:GQ:K!s/$EQ:Fp+01P!%<iX!%ZTj4pO3S:P!%ZT8!%XvJS:Q!wE00!wE+S:RQ!%X^6S:S!%-='`f<!%XaZ!~f$!s/$HQ:If?f>!%Xa;Q6:Q6P!%Wa$:TO2Q2pQ:T!%W8:P!%Wa$:U!sO&U!sO>^O2S:V!sO&V!%Wa:P!%Wa$:W!sO&W!%Wa5:XeQ:XeQ6AQ6PQ6EO2S:YeQ:YQ6GQ!%V#'X!#X<%7x!#WN/!%Tt$:ZeQ:ZQ4y!%Qu+^Q8hQ6TO4S:[Q!%R6-!s?%WO4S:\!s?6YO4S:]!#6g%^!%R>'8g!xW$!%Ej,8!%E[4!#A?$Q!%EX'8g!#D'&!sf$!sT0!%QbXcO!%Qb/!%K61!%xbh!%;h:6jQ!%Ln3e!#930e!t^'N!#31T!s+$!%6I%!%Am$8g!#Dz'8g!%LX68h!%LX$:_!%LX0:_!wa4eQ6o!xN$!%LS+Q6q!$v0+!xk%!%L$%!s1%!$uz3:[e!}+$\Q:^!y,&7Q!y,3!#BV,!ti$`!tY4S:a!y?37QO2S:bQ1dQ7V!%Kd$:c!y8H6zQ!%J7&b!tG+Y!%J7U:d!%J7~!%J7S!#7H$e!%J70:f!#7K+!%J7beO2S:gf!wV$h!%J2F!&Xl$f@!%J2a:i!{C%7Q!$+f$:jQ4jQ7QO1S:k!{I859O2S:l!sU&m!{L,l!yq6n!{O+!%J2,!%I|-!{O$!%In&!s1%!{O5\!{O%]!%In+!{O+:aQ!%$N7_!$,I&!%ID<:bQ:cO!%ID9^Q1[!u}$!#Ob-PO3S:oO!%ID]!%H?O!yv-!%FdZ:hQ!%ERE!yb++01[!%ERm:oQ7HQ!%CB'^Q7Q!$+S':dQ:iQ!%?m-:`!%?m1:`Q!%?`'@f1Q!%?[6]O2S:p!%<y$:q!%>W+:p!%?Q$:rO2S:s!xU%!sG2!#|O-2S:tQ7XQ:qQ:s!sO37YO2S:uO2Q7[Q:q!%?/?!%>b'7]Q:rQ:uQ!%>R^7_Q:pQ:p!#U|%:p!%=k&Q!%<i/:t!%<iS!%;},!%;0D!%9Qj!#L#&!%9N47gO8S:v!%e2S!%7W0!%6}-e!%6x%!%6J&S:w!{o;!s+$!#iP%eQ1PQ!%6C+A!#<$$!{nSP!#3r%!%660:jQ!#6S&:n!#3~=:m!%66=!#>Y$!%66,!%6$-!#6M$n!#6M+!%5r5:]!%5r+Q!%5m'!s`%rO4S:xeQ:xQ!%51+Q7uQ4>Q!%5+$2cQ!%5++:yQ7wQ:B!%4`+ZQ8w!%3l/!$jk$_Q2RQ!%3M$1!+zM3!+u&1:zO1S:!%3n8!%3a'!%3Y'!%3Q'!%3I'!%3A'!%394!%31'!%3%'!%2y'!%2q'!%2i'!%2a'4`!s8'!sn+!%2I&!%2A'!%29'!%21'!%2%'!%1y'!%1q'!%1i'!%1a5fQ!%0`ZQ8IQ8JQ8OQ8QQ!$y`$8WO9S:|Q:5Q3OQ!$x=3!s@$O4S:}!#b[$8ZQ!$x8+>Q3PQ!xO%!$x3$!xU%!$x-$8w!$x-4:}!$x-$Q!$t?<!$_s+[!$GZ=^!#~l;!%;M%!$D'+_!sY-!$KMA:~Q8iQ:|O1S;0!$t27Q8kQ8lQ:BQ8mO2Q;0O!$s{';1!#`U%!$oq']!$]OA`Q:~Q:|!$Sm6[!{{&`!#nW%!$9i%!$ij&:~Q8q!tw&2!$Io&:~!sX%8t!s@&3O!$sYH8|Q!ue0;1Q!$kYB!u+-!$kY8!te,!$kY&!t]:!#q`I^!#q`%c!$@:$;4!#qcVd!#qc'ap+01b!w$&X!&fc$;5!#qgD`!#p/%!#qh<`f1O2S;6O!$qVY^!{\>a!{\<`!{\3b!sY-!{\B;7!xm4!{/+!u>2!xx1cQ;7!xx/;4!xx4;7!xx-;7!s\&!xx3!uw&92Q;0!$p3,!tW+!v{+a!|`BdQ92!|`:_!yW&d!|`1!$p3&92!tw-9!va$d!tw3!ziJb!t8&g!zi&8!ziWh!zi+ep+0!#kT$dQ!zaGd!zaDd!za%9!$]QLfQ96Q;0!$nf,!wb+93Q;!$ed>g!{>&b!{>>e!{><d!{>3!#Ze-!{>C:!z[08!xb+!$n]&;:!z[/:!t|%!xb3!ue35Q!$hK?h!ue&c!ue>f!ue<e!ue3g!sY-!ueC;!{`:c!zN&h!{`1!$nK&;;!u|/;!sP%!u|0!{^Jf!t6&k!{^&!$f3Wl!{^+ip+01j!t]&!{^Fh!{^Dh!$nFR!xd,!$n=&g!#4/A!$@8&f!xm>i!xm<h!xm3j!sY-!xmC=!{T0!$fZ+!#z2&;=!xV/=!t|%!xV1!u@/lQ9=!yg:g!xW&l!yg1!$lr'!t7/9!t7$l!t7/!ye?9F!$YlV0!yK+mp+01n!tA&!yKFl!yKDl!$lSXnQ9E!v]/!$b#,!$k30j!y@>m!y@<l!sV&9I!y+B>!xc/>p+01o!wR1!tl%!$e&+=Q1[Q:zO1S;?!$e2,!#gO1mO!$-w'!$dx,S;@!$j/2!t#2!um+k!um>n!um<m!um'M!umBAQ:!$j/';!u;&!$j/4!$b^,>Q!ue+!$Il'W!#cG$;BO1Q9XO!$i76;@Q!$i2$;B!uD$!s}%!$[j+?!s},!$:=&Q9TO!$hI4WQ4jQ9W!$hI-!tk3!$c[&!$h7-!$gN$:z!&zD$;CQ;?!#[N&zO!$hE0;C!$hE';?!$hE0;D!{\&!su-!$hE%:z!$NT$;EQ;?!$LE';?Q!$hE'9[!tv+!$h'+4Q!$1G/21!yA%!$f?53!xc%2!$1g$;FO2O3S;G!v?/Vf1Q;C!$gx,!$c0,@Q;C!tB&3Q1[Q9u!t6:!#t/%21!yJ$!$q{+Q!$\&3Q9iQ9jQ!$[s`5!u|$p!$g&+;F!{#&!$[s~!$[s>!#~{$!&t2+;H!#_@'!$ZaQ:RQ!$ZG?8fTp+01o!$ZGO!#s`';F!#f_$;FQ3dO2fWfVO4OJ!$kFIQ;Gg02`iS;I!yw'!wF'O4O:!yA&5!z]22!z]<4!yM&3!yM+1BQ!t&+!xT$3!sT,5!sT&4!sT$4g02b<!wV&!$Ue$R!t<$Q4!}S$!$UK+!#:6-!sg$6O!|@$!{g'!#7^$1RfD!sa$f<Q4zQ3O!#W<$Q4zQ9g!#:3%!$W,&!,3d$ZO2!t&5!,i{+!tc/3Q4}!tc;!t`%!t^7E!s\$f=Q4}!t^-}!t^8EQ!,jY1!t[%!#<j%!'l<%26p+027Q1e!wR'fQ!&/jh!$M{87G!#hfACQ3L!$M{0!&0-9!#f&$2!#mJ'!#?@%!'6aO!~{~Q!~N-;H!~NS:h!~N>=fYO!$aQN!']v/Q3^!x`%!#vC&2O1S;J!~b&J!'T$%!#<T%1]g02cLS;Kp+028O1O!'O7$cQ6\!$cr$!sU%!#<F'!%uE&28O!&GA-;Lg02dfS;M!sn'!#ze,;L!tK&L!tK'!'_>G2<f5f4f6!tB,9!tB1N!'_E/!#3;$f4Q;NO3S;O!tB&OQ!'^y7f5!s},:!s}/O3S;P!sb&P!'_'M2:!$xK%?!#I;%!#HDT@!$wS'=p+02>!uz$!#HDF2<!#HDB2<!#HDO!vG/7!vG,<!vG1!vD%!sL%8!sL,=!sL1!vb%3fp+02Af:f9!sP,>!sP/!#G7,!sE,O!&=h,f;f5!~/H9zQ9}f!sl'E!$3W%O!$ccP!$Q&9f;!#I20!t3&?!ty1O!'J{E!$RK$!se+!vw0!$QK,Q!'_yG2Bf;f:f<!'_p$3q!$U\&Af=!$T8$!'_&,!xl$C!$Uf-f<Q43fO!$l{=@!#J`:2?!#Si-f;!uJ,@!xu2!#J~@QO3S;RQ4;Q4!$i4'!#>{'4`O4S;S!#o^&f1!wd<=Q!$Ue'43fP!uH>A!uH<@!uH0<!uH,A!uHPT!$W4%!y&J4kQ;T!$W9:f<Q;QQ;S!$VL+;RO2!$VJ&!sD%!$Ur$!vD,O3S;UO4S;VeQ;V!$VO-f=Q;TO3Q;U!$V>+!s:$Q!sW%WeQ;WQ!$V;,fQ!$V8$;X!#A34B!#72$YO!$VL1fQ!$VI$;Z!#@/1A!#4U$S;[Q2v!#BY$yQ!s3$f;!#{j%!sn,!t@%!x<%Q!x<0;Y!x'8A!x'0=!x',B!x'P\!$VK5!u@%4kQ;\!$VK+!$E[$S;]eQ;]eQ5<Q;\f!wS$!$Uj15BO3O3S;^O3S;_eQ;_Q!'EP;2C!vs%`O2S;aQ2pQ;`!$Up$;bO!$Up82BO2S;c!$Up$2B!$Up$;dO2S;e!sQ/!v7&>!v7,C!#;D2fO2S;g!tD$f!$V9$;hO2S;i!$FP$;jO2S;k!$V9$;aQ;b!$E^W2JO!$E^$S;l!s8,!u{$fs!$Eam!tR-!&nz\!$~x:!'>FA6}Q3LQ!'>;-;!&ok+!'<JV!'<G6Q!&bu$O2S;nQ!';xB!$HJ+\!wM/!#B2+oO2S;p!$H]'!wZ,A!$Zj];kQ!$ZjQp-0!wt1!$Zp+!'7n[!wtC7fQ3LQ!'7'N!t6:~!'Dj:6O6!$ZJ]!xq%i2h4__p!#8p$h!vF3!y&'!$Zi$!xE,qf1!#G'&:Nf5O2Q!$Z]B!yF%!s+$hf0Q;lQ;!}p1!y,&!}c&1O8!y/S;eQ;j!s/$cQ;dp+029!#3PG:QQ!$XS+2Ife!$XSZ;i!$XS%;gQ;hf6f5!$XS?43fR!#9y0`!#9y7B!sE'f!#9[Ar!$YK$;!';J$Q;s!$Xz9;r!$YK$;t!sO&t!sO>^O2S;u!sO&u!$YK9;r!$YK$;v!sO&v!$YK5;weQ;weQ6AQ;r!$YK$;xeQ;x!$YK'f!'hv=2D!#B?;C!#=:/?!#4:+D!#=:M!$ZT$;yeQ;yQ!$ZT&fAQ43fT!td>E!{v%z!tg8D!tg0@!tg,E!#>{O{Q!'/W-!#FN,1eO3S;|!'/W$;}O4S;~Q!$\-&fAQ!s`259!s`1<0!s`%<1O4S<2!s`;<0!'06$<3O4S<!'cN%<5!#=G$!#8L';z!uH-!$Ov&;z!$u'$!$\LJ!#4&+!&z{P!'YDq6f!#eZ&<6O8S<7!#6UM!#<B,!'Y,-6kO!$i_&<8!#5z98!#@]-LO!$_=-2L!#;~&u!$_=~!$_=$!#@f\;!'0bt4pO3S<9!w]$!'0T'<:O8S<;!#A#a;n!'0Q0!zh'!wn'<!#A2RN!#A2/<=O!$bf+2N!x/'E!$bfd!$Z-0;{!$bQ$<>!}86<>!uN,!$bQ%;{Q;|!&}45;}O3!$Jd$!~_%!&Yc';}O3S<?!$Jo$;{Q<?!$Jo4;~eQ4yQ<2Q<5!~v0!#Nh,DO2S<@!v@/AO2S<B!ty'@!ty,S<C!#eBM!'/0Z!~7K!t5'dQ!}r7!%@@$K!u]+B!$cqU<D!$cq~!$cq,!$\>,!|NQ!t>,:hQ!|%=!#A~'M!{T%i!$bz&S<E!v-M!s+$!{W?59O2S<F!yb/G!{Z,F!{Z/S<H!{]'<0!{]6<1!{]:<1O3S<I!{],I!{]5<2!{]%4!#D$%1cQ<BQ<C!#AY$3~Q!$U1,fAQ1[Q<AO!$b-3<JO!$b-~!$b-9!|-E!#7jE!#<]D!#LC8<6Q<:!''G&!zF\62Q7BQ!''%-7EO!'&x-!xu,!#Kd1!#Kp=!{%5+02D!$dAj3~Q<J!#v/h!#umB!%Dj,!#uk;3~!#uVO7I!{/%<A!#d{'!#4i~!#4i:!#?Cg6fQ3C!%/k%!#?@&!zJ^!#?1'6k!#4E+!#?6,!z,;Q!#5oZ!$jW/!#<X0E!#gO-S<K!$js1<K!$js+7!$js0!sl/F!sl1L!$k$$<MQ!$j6'<L!$k$$<NO2S<O!#5L$!sG2!#?z,O2S<PQ7XQ<MQ<O!sO37YO2S<Q!$k$$<M!$k$K<NQ<Q!$k$b<LQ<L!$6X%<L!$k$8<P!$k$~!'#2X7d!&~|Zd!{d$!#]34!$kGc!ya%7if1!z2$!&{o%i!xw1Q!$kPG2N!$kP0j!{C%!$kPh1cQ<H!#==;G!'Ca+!%K~+2!#=J'O!$kW+!#>u$<0!&zd5<3!#?B:3O3S<R!#?B+R!#?B54!$kj2!sk%!&z9$;}!s/&<1!s/'3Q!&zC'<SO4S<TeQ<T!$l32Ag02f2S<UQ7wQ;^Q6EQ<SfU!#X+7F!#Yj;E!#X%/AQ!#Lr'F!#X%@S<V!$m1+:zQ;EfB!$m-%7!$l]~!$l]Q!&x@%fO!sv'!$leX!$mL+!$leF<Q4U!um+!&wE+<Q4WO1Q8!&hS]S<WQ2^Q8GQ!&v]%!#[M%!#{W-Q!&vb+<X!$m[%!&hg$;|!s/&<0!s/-!&hy'<YO3O3Q8RQ<Y!t4$!&hEC!y5&!&hJ38VO3O9S<ZQ;U!$nk7!s@$O4S<!&h&'Q!&g}1!{=%8]!yr$^!$nk+<VO2Q<S!$nk/<!&gs%Q;D!$nk@f!'lA=2G!|2<!'qU%!|2&B!|2,G!#a5N<\Q8iQ<ZO1S<]!$nr>;^!$nr$<]O!$nr'<^!#yc%8oQ1RfX!$X+=fCQ<\Q<Z!$Ug2fVQ;EfC!$Ua0!$f}&<\Q8q!tk&_!$NN&<\fCQ8t!s=&`O!$ncH43f!'nX=2H!w,<G!w,0C!w,,H!w,PaQ!v}0!vX2Y!vX?DQ<a!vX7WQ;CfD!vX:aQ!vP-afDQ!vH:!$8=IG!$8=%L!$8=[M!$8='Jp+02Kp+02I!$8=GI!$8=CI!$8=P!y&-!&n/=2J!y&<I!y&0EQ;o!xnDb!xn=!,v41!xh-FQ<b!xh7YQ;C!-dk'!xh3b!xh/bfF!xh5!uu,!&l6=2K!uu<J!uu0F!{y,K!{yPcQ<]!$qe,!v1+!xE$f!&l7>fGQ<c!v77ZQ;CfG!v71!$qY&<c!v7/cfG!v73!{qJK!{q&P!{q\Q!{q+Np+02O!|,$!{qHM!{qDM!$bNP!xt$!&kZ=2M!xt<L!xt0H!xt,M!#unN<]!$rt,!xq+93Q!,uo1!xk-JQ43f!&jb=2N!u&<M!u&0IQ<=!zdDd!y~7]Q;C!-av'!s:&!$ru&<d!y~/dfJ!y~4!uc35Q1Rf`!{V?KQ43f!$}q=2O!ui<N!ui0J!wm,O!}cPe!u}7^Q;CfK!u}1!$rv&<e!u}/efK!u}1!|{J!+ye%2!+ye[2!+ye'2!|-$Sp+02Q!|{HQ!|{DQ!$rpR!xb,8Q1Rfb!xb?NQ43f!&g{=2R!xb<Q!xb0M!xb,R!xbPf!xb7aQ;C!-^<'!s:&!$s&&<f!xb/ffN!xb2!uR+OQ43f!$}i=2S!uR<R!uR0N!uR,S!uRPg!uR7bQ;CfO!uR1!$tE&<g!uR/gfO!uR/!{4JS!{4&X!{4\Y!{4+Vp+0!s0%U!{4HU!{4DU!$tYTfQQ43f!&i`=2U!x7<!+zD/fP!x7,U!#96O!x45eQ;C!-Z>'!s:&!$v3+f!&iD=2!+st;2!+st/fQ!t|,V!z5Ph!y[/hfR!y[1!u=0fQ;CfS!sB$S<i!s=+=!&[N$fSQ!$TH/!tY%!$N?0!$h_2fR!u,,W!u,1S<j!u4%!$w/$<k!$w/1!tO0!vi+!%$5=2W!vi<!+lX&<j!vKBl!&b5,<lfSQ<X!vK;gQ;CfT!xb1!&^p%fT!vH5W!vHCS!vH,X!vH1!vE-!|8%!$wp$<kQ9OQ!&^W>fiQ;C!-Vj'!s:&@f0Q9AfV!tq5Y!tqCU!tq,Z!x;3mO2S<nO!$xv/!&^W:fhQ;CfU!tf1?!&^N$fU!tg5X!tgCT!tg,Y!vZ<!$v6y]fV!v7$!tK$!tI,S<oQ<mfW!$j@~!$j@-!#sH:!&MtC!$8MF4!#kTG64!&S23!$k|R!&Nr$!#{@$;qO!$Ar$q!&S8-!#k'4!#z}'`f|!|x%!$wlW<m!t=%<m!$wl$MfL!$wlL]!|a-!#4&$<o!zi$!{y$;I!|L%!y%$O4O:!y'j!wS?9yQ4o!$=O+!wMN1Q!sf$|Q9!';y$!$261a!uV$O!$fkM!sx&!#>[0Z!}\-2!~N2Z!~N0!&A;'!sJ0[!sJ/!vG$!#3h/lQ;CfY!#3h0C!#3h%Y!&pH:fX!#3N+]!#7&=012If!uG3[!uG/S<p!#5M5kQ;CfX!tc1B!tc&XQ1[Q<p!td7W!td,\!#54<!#B?$!${g&fnf1O2S<qQ!${f-R!#4_$2!#BS$012VS<r!$|C/\!s]%sQ<r!&UB%<sO2Q<qfff1Q:0!${g$RfE!sN%tf=f1Q9~f1Q2b!&PU+O2O!yp%X!s+$Y!#f]1!&cn$9pQ!/OV-2!/hH,2!/hH$Q!/OH%<uO!#f}$!#Dn%<tQ<s!#De0Q!&oYG2!'>7%2b!#G5[c!#G5'`!{t%+02_!#G5G_!#G5'S<v!#G8:_!#G8JfD!&oQ?2!'Hw%2a!z,1E!&oNmE!&oNM!'Ii'2_!vZ+^!vU4!/4F$YO2S<w!v_5^!v_&S<x!#Jq4g!v_&^!v_CQ9Af!wd6!+WR,!wi%y!}?5Y!}?,^!}?/S<zO3S<{!#A@$|Q!&pJ'!wV-[!wV&!%]v$S<}!wY+DQ2TQ<|!s>&~!w]dDO<S=0!w`La!tJ$!wa$^!wf+]!wa&S=1!wd0D!&pg82]!#OQ,S=2!wa01RfFf1O!&t+&!%aZ40S=3O2S=4O2S=5O2g02g:Q1OQ!vC-mQ;C!-kd&<~f\f1O6Q4yQ=0Q=5Q!&q1_2[fDQ<u!&p{$2Qf0!&p{$=1Q=4!#9q%<!&`Q$!{OHQ9Af[!z{8!yE+=6!#FE7!%6d+!|,&!s<$!yK%!z4%_O1O3O4S=!$~r,_!#8a5!so$Q=7Q=6!t%&=7f0O3O4O:!#:]%3Q1]Q!%,l$^O1O1Q!%,0$^!%,0$!yOI!|X$!|76!u?,!yc&!u?+_!|M,O3O4Q<z!#:c&!z?44=O4O:e!wQ$2Q=3Q!&jj'DQ9qO2S=8!#O}+!&jF>!%jX;2!%jX&<{!#UH@9sQ<W!&jA2!#?r,]O!&Bu$O1S=9f@!&jH-=9!%8a,=8Q=9!&jH<^!sm&S=:O!&j@/<v!#=E&Q!&j;1=:Q<xQ!&j#~!&j#'<9!&j#/:e!$6&'!#E2S!&iy%eO2!&B2$:g!~p&!#EA1e!v9$O!%,-P<wf0!$VJ%Wf0O!&i&/i2HF!s@$ii2j4Hms!t%%j!s+$Ti2k3HM!s9%k!s?/!s+$!&iB$ji2l5Hinv!#WS$l!&hnDm4Hfr!#9r$m!sTEn3HR!sS%n!sSEo2!sR&o!&iK<!u2$_!s+$`!s+$a!s+$!&i6$!&hj$d!s+$ei2p2WP!s2$pi2q3RD1!s3$qi2r4Fv1!'k]$ri2s4Fv1!tS%s!tG+0!ts5!vr%t2S!sn%!,z:$ti2u2A!$:O$ui2v3A!yE&vi2w3ob!sR%wi2x2m!s2%xi2y3HM!s3%yi2z4Hms!s4%z!t3%!s2-!wl%!,UJ$!&n$E{4Hfr!uO%{!sTE|3HR!sS%|!sSE}2!sR&}!wcg!sp$g!s+$!&m[9P!&'1$!,uB+!s<$Ff1O!|<%o!si%f0O1i2~1s!wz$12~01021112_1112Ni302s!tf$3!tl%pi313RD!s9%1i323Fv!uN$32i333F!{o%33!xwD342S!sl%4i353K28!s_$5i362K6!s2$6!sk?!vt$372K5!sR$7!vt7!sR183K24!sS$8!wuD393K19!sS$9!sSE:3K23!sS$:!tUE;3K2!}]$3;!sSE<3K1!v7%<!sSE=2K!u%%=!sRE>2K!s~%>!sRE?3K3!xR%?!sSE@3K3!xr%@!sSEA3K2!u%%A!sSEB3K2!t$%B!sSEC3K1!y\%C!sSED3K1!y]%D!sSEE3K1!x-%E!sSEF3K!#5q$3F!sSEG2K!t#%G!sR=i3H3HK'!|G$H!s_$!~^&i3I5Hfout!sh$I!s;$!~m&i3J2H7!s>$Ji3K3H2!uc%Ki3L2HM!s2$Li3M2HK!s2$Mi3N4regs!s4$N!sk$Hi3O4!t,+Oi3P2!&}&$3Pi3Q2ob!s2$!$J_$Mi3R2SV!s8$Ro").
Qed.

Lemma tail_sim_bk : forall SV m f regs,
  KR regs -> MEMI SV m (f_ob f) ->
  getr regs 25 = zw (P0 + fidx (f_from f)) -> getr regs 7 = zw (P0 + f_out f) -> getr regs 26 = zw (f_len f) ->
  1 <= f_len f <= 2 -> 0 <= f_out f -> f_out f + f_len f <= ON -> srcb_ok ON (f_out f) (f_from f) (f_len f) ->
  let f' := copy_tail_bk X f in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x454)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
   /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 14 = zw (P0 + f_out f')
   /\ (forall q, reg_in q [14; 21]%bv = false -> getr R q = getr regs q)
   /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
Proof.
  intros SV m f regs HK HM H25 H7 H26 Hlen Hfo Hfon Hsrc f'. subst f'. rewrite copy_tail_bk_cpn by lia.
  destruct (w3_tdc_bk SV m (f_ob f) (f_from f) (f_out f) (f_len f) regs HK HM H25 H7 H26 Hlen Hfo Hfon Hsrc)
    as (R & m' & Hms & HK' & HM' & A14 & Hfr).
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  rewrite cpn_bk_ob, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_out, cpn_bk_dist.
  split; [exact HM'|]. split; [rewrite A14; f_equal; lia|]. split; [exact Hfr|]. repeat split; lia.
Qed.

(* the copy loop and its tail, from 0x484 (len < 3) or 0x420 (len >= 3) to the loop top *)
Lemma w3_core_bk : forall SV m f regs,
  KR regs -> MEMI SV m (f_ob f) ->
  getr regs 1 = zw (P0 + fidx (f_from f)) -> getr regs 14 = zw (P0 + f_out f) -> getr regs 26 = zw (f_len f) ->
  0 <= f_len f < 2 ^ 17 -> 0 <= f_out f -> f_out f + f_len f <= ON -> srcb_ok ON (f_out f) (f_from f) (f_len f) ->
  let f' := copy_tail_bk X (copy_while3_bk X f) in
  exists R m', msteps DPImg.psegs (mkst regs (if f_len f <? 3 then ((waddr! (AddrP.f_inflate_fast + 0x484)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x420)) : word)) m s6p_rom)
                      (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
   /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 14 = zw (P0 + f_out f')
   /\ (forall q, reg_in q [1; 7; 14; 21; 25; 26]%bv = false -> getr R q = getr regs q)
   /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
Proof.
  intros SV m f regs HK HM H1 H14 H26 Hlen Hfo Hfon Hsrc f'. subst f'. rewrite copy_while3_bk_cpn by lia.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)) as Hq0.
  destruct (Z.ltb_spec (f_len f) 3) as [Hlt|Hge].
  - rewrite (Z.div_small (f_len f) 3), (Z.mod_small (f_len f) 3) by lia. cbn [Z.mul Z.to_nat cpn_bk]. rewrite fset_len_id.
    assert (Fa : 0 <= P0 + fidx (f_from f) < 2 ^ 63) by (destruct (f_from f); cbn in Hsrc |- *; lia).
    destruct (w3_tc0c m (P0 + fidx (f_from f)) (P0 + f_out f) (f_len f) regs HK H1 H14 H26 ltac:(lia) Fa ltac:(lia))
      as (R1 & Hms1 & HK1 & A7 & A25 & A14 & Hfr1).
    destruct (Z.eqb_spec (f_len f) 0) as [L0|L0].
    + rewrite copy_tail_bk_cpn by lia. rewrite L0. change (Z.to_nat 0) with 0%nat. cbn [cpn_bk]. rewrite Z.add_0_r.
      exists R1, m. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM|]. split; [exact A14|].
      split; [fr_weak Hfr1|]. repeat split; lia.
    + destruct (tail_sim_bk SV m f R1 HK1 HM A25 A7 ltac:(rewrite (Hfr1 26%bv eq_refl); exact H26) ltac:(lia) Hfo Hfon Hsrc)
        as (R2 & m2 & Hms2 & HK2 & HM2 & B14 & Hfr2 & E).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
      split; [exact B14|]. split; [fr_chain2 Hfr2 Hfr1 | exact E].
  - set (k := Z.to_nat (f_len f / 3)).
    assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
    assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; lia).
    destruct (w3_loop_bk k SV m (f_ob f) (f_from f) (f_out f) (f_len f mod 3) regs HK HM H1 H14
                ltac:(rewrite H26; f_equal; lia) Hk ltac:(lia) ltac:(lia) Hfo ltac:(lia) ltac:(apply (srcb_ok_le _ _ _ _ _ Hsrc); lia))
      as (R3 & m3 & Hms3 & HK3 & HM3 & C1 & C25 & C14 & C7 & C26 & Hfr3).
    set (f1 := fset_len (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)).
    assert (Ef1 : f_ob f1 = cblit_bk (f_from f) (f_ob f) (f_out f) (3 * k) /\ f_from f1 = fr_add (f_from f) (3 * k)
                  /\ f_out f1 = f_out f + 3 * Z.of_nat k /\ f_len f1 = f_len f mod 3
                  /\ f_in f1 = f_in f /\ f_hold f1 = f_hold f /\ f_bits f1 = f_bits f /\ f_dist f1 = f_dist f).
    { subst f1. destruct (fset_len_fields (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)) as (-> & -> & -> & -> & -> & -> & -> & ->).
      rewrite cpn_bk_ob, cpn_bk_from, cpn_bk_out, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_dist.
      replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat by lia. repeat split; lia. }
    destruct Ef1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    destruct (Z.eq_dec (f_len f mod 3) 0) as [M0|M0].
    + destruct (w3_td8_0 m3 (P0 + (f_out f + 3 * Z.of_nat k)) R3 HK3 ltac:(rewrite C26, M0; reflexivity) C7 ltac:(lia))
        as (R4 & Hms4 & HK4 & D14 & Hfr4).
      rewrite copy_tail_bk_cpn by (rewrite E4; lia). rewrite E4, M0. change (Z.to_nat 0) with 0%nat. cbn [cpn_bk].
      exists R4, m3. split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HK4|].
      split; [rewrite E1; exact HM3|]. split; [rewrite D14, E3; reflexivity|].
      split; [fr_chain2 Hfr4 Hfr3|]. rewrite E5, E6, E7, E3, E8. repeat split; lia.
    + destruct (w3_td8_nz m3 (f_len f mod 3) R3 HK3 C26 ltac:(lia)) as (R4 & Hms4 & HK4 & Hfr4).
      destruct (tail_sim_bk SV m3 f1 R4 HK4 ltac:(rewrite E1; exact HM3) ltac:(rewrite E2, (Hfr4 25%bv eq_refl); exact C25)
                  ltac:(rewrite E3, (Hfr4 7%bv eq_refl); exact C7) ltac:(rewrite E4, (Hfr4 26%bv eq_refl); exact C26)
                  ltac:(rewrite E4; lia) ltac:(lia) ltac:(rewrite E3, E4; lia)
                  ltac:(rewrite E3, E2, E4; replace (f_out f + 3 * Z.of_nat k) with (f_out f + Z.of_nat (3 * k)) by lia;
                        replace (f_len f mod 3) with (f_len f - Z.of_nat (3 * k)) by lia;
                        apply srcb_ok_adv; [exact Hsrc | lia]))
        as (R5 & m5 & Hms5 & HK5 & HM5 & D14 & Hfr5 & E).
      exists R5, m5. split.
      { eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
      split; [exact HK5|]. split; [exact HM5|]. split; [exact D14|].
      split; [fr_chain3 Hfr5 Hfr4 Hfr3|].
      rewrite E5, E6, E7, E3, E8, E4 in E. destruct E as (? & ? & ? & ? & ?). repeat split; try assumption. lia.
Qed.

Lemma w3_bk : w3_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem).
Proof.
  intros SV m f regs HK HM H1 H14 H26 Hlen Hbeg Hfon Hsrc. cbv zeta.
  destruct (w3_head m (f_len f) regs HK H26 Hlen) as (R1 & Hms1 & HK1 & Hfr1).
  destruct (w3_core_bk SV m f R1 HK1 HM ltac:(rewrite (Hfr1 1%bv eq_refl); exact H1) ltac:(rewrite (Hfr1 14%bv eq_refl); exact H14)
              ltac:(rewrite (Hfr1 26%bv eq_refl); exact H26) Hlen ltac:(lia) Hfon Hsrc)
    as (R2 & m2 & Hms2 & HK2 & HM2 & A14 & Hfr2 & E).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
  split; [exact A14|]. split; [fr_chain2 Hfr2 Hfr1 | exact E].
Qed.

Lemma w3c00_bk : w3c00_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem).
Proof.
  intros SV m f regs HK HM Hfr0 H14 H26 Hlen Hbeg Hfon Hsrc. cbv zeta.
  destruct (w3c_head C m (f_len f) regs HK H26 Hlen) as (R1 & Hms1 & HK1 & A1 & Hfr1).
  destruct (w3_core_bk SV m f R1 HK1 HM ltac:(rewrite A1, Hfr0; cbn [fidx]; rewrite Z.add_0_r; reflexivity)
              ltac:(rewrite (Hfr1 14%bv eq_refl); exact H14) ltac:(rewrite (Hfr1 26%bv eq_refl); exact H26) Hlen ltac:(lia) Hfon Hsrc)
    as (R2 & m2 & Hms2 & HK2 & HM2 & A14 & Hfr2 & E).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
  split; [exact A14|]. split; [fr_chain2 Hfr2 Hfr1 | exact E].
Qed.
End Walk.
End FXG.
