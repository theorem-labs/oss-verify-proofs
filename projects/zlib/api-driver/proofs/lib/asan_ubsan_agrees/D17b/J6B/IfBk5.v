(*            (E24b, IfBk6): inflate_fast's window-copy legs in inflateBack's mode.  The window IS the output
   buffer (WB = P0), so a window byte FWin i is read at P0 + i from the LIVE output cells, and the model is
   InfBack's cp1_bk.  J6U/If6_5's wlegA / wlegB / wleg2 / w3 walks, with the reads swapped: the trips are the same
   machine code, each one load before its store, so each read is a byte of the current output array. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_5I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6B Require Import Ifw5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfBkModel.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IfBk5 () := KReplay.lz_vm "#$D,I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>3na!t'$5stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u=G1!ts\4D17b3J6U5If6_16KREGS6C9!suZ3J6S:InffastCtx6ffx_of!val<InflateState:is_lenbits!t/y;is_dist!t0$!v0_8ISLayout<codeptr_addr!v4~encode!v4~ist!t0$!v4^U!y>/MEMINV!{+bD6U6Segs6u8s6u_segs!}ss7arr_len!vyy9ic_outbuf!#4E15Logic2eq00C8!tH[PropExec4getrK!#7%C1!#7%=Z!#6\-!tp-4True01C!t'@4BvWf!yP\2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!vf83and00!s^<2le!sB>t!t>=pow!vR@1C<!#7LaB5IfBk53FXG4Walk;src_read_bkK!yI;1!yc:x!ycg3rdnK!#>+?2!sEA1K!#<pB1!#;t:?!s<26BvBase=bytes_le_to_Z!~`xget!#5Q^B6IfwCtx9MEMI_ob_bI!wO[6CatSim6msteps!~}hmkst!#70k7s6u_rom!#D~<bool!}D>3eqb!uK\7CatExec6w!y&$!y_SZ_to_le_!sc%!tp<sub!#4}^9!#4}$Tac6reg_i!|^=!#Hj$2!sFB!|`=!w2%2!zyg:!zy$map_P!#8<@;bv_unsignedC!#747not!~bD2!}}l;!#<_%Fast6x_la!{S^!t&?5x_end!t%x7x_wnext!#9c?3!zn<4lxor!#<ni5zaluwK!#L=?5Instr5aluop!te>8eqb_spec!#31;7reflect!#P+-5Lists7ListDef6Forall02I!uU^6!uU%8sidecond00C!stgc_denot!#30h3mkEC!#<F;app!#4?iNoVals!ssi2F0!usjF0'K!xOo1!{#G;branch_!sX$5K!|Ni4expr03!stp2!stp1!w0p5!w0T!uDq;!stp<!#4{;>pow_pos_nonneg!#HP7!#MC$!#A0<:pow!sf9!~I,:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v3$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#Gg<uni!t\?4ki!#59$!t|D5!sJF4K!uHL!tA77EnvRing5PE!#3c$!stC3Op2!x38!sp2!#G;=!v>$!uvG3!t\I5!t\E3!x;<8B!t<&!sH6!{H-CZ!sT$Checker_sound!#IMA1!sxA=!sx0!sR6!{@&4find!#Z<j!#Ii98eq_ind_r!#4`<add_0!sG>6modulo!wxI1!sm<9mod_small!xCE7!v4j6szwrap!#E'bAux>!sp%32!u9'!#G<@1!#FFe9scs!#FGn=!tj%_of_rev!#]Z73and!u2a!t=,7pins_okI!#>En0!}P=pro!u2b!|]/vv!u|i8vb_go!#IOk8f!sup7rg!su$!#O&e6region00K!srm!|Tg7flat_ok!#O%<s!#7'`!u&'sok!t5@fst!#^SJ>Riscv!sE+8store_ok!#7I<to_na!#3-i>symex_!tC+!#7T4;ZifyClasses;rew_iff_rev!#HJ2Peano2le!#BP7!sk/5mkrel!uU=of!uU$!sF24Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#<A8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`E!#W1k8!~t&!#3ki;!yf&ou!#`3]!$%s2fastC6!toi4RVal!#4ee9sym_state01!#6Pfsentry!#6Ph!sr&!tfg!u]-!#`=f3run!z#j!uZ$!ti%!#7-;6length!$5k=N00!#k-@5bv_eq!#::fregs_ok!#9ug_reg!#>Ujchanged!stjsr_pins!u\f5sr_i!#=Dginv!w?i4s_pc!snf9mem!#Idd!vF+_log!#:\76!#Ow$!$$Q9x!$:>l<!$:>$_frame!#QR;tra!y0h6s!#~i$3!}o%7tactics<f_equal_help!#Q-D4!{Xi:!#yS$_sub!#XZE7!#c975False00".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Notation KR := (@KREGS6 sp ZP S I0 P0 P0 X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV s6u_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).

(* If6_5I's leg statements at WB = P0 with the back-mode copies *)
Definition wlegA_bk_stmt : Prop :=
  forall SV m f (n : nat) wi regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin wi ->
    getr regs 6 = zw (P0 + wi) -> getr regs 29 = zw (P0 + wi) ->
    getr regs 22 = zw (P0 + f_out f) -> getr regs 7 = zw (P0 + f_out f) -> getr regs 5 = zw (P0 + f_out f + 1) ->
    getr regs 1 = zw (Z.of_nat n) ->
    (1 <= n)%nat -> Z.of_nat n < 2 ^ 17 -> 0 <= wi -> wi + Z.of_nat n <= ON -> x_beg X <= f_out f -> f_out f + Z.of_nat n <= ON ->
    let f' := cpn_bk X n f in
    exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x438)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x46c)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f')
     /\ getr R 22 = zw (P0 + f_out f') /\ getr R 13 = zw (P0 + f_out f') /\ getr R 9 = zw (P0 + f_out f')
     /\ getr R 6 = zw (P0 + wi + Z.of_nat n)
     /\ (forall k, reg_in k [1; 5; 6; 7; 9; 13; 22; 29]%bv = false -> getr R k = getr regs k).

Definition wlegB_bk_stmt (hd : word) : Prop :=
  forall SV m f (n : nat) wi regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin wi ->
    getr regs 6 = zw (P0 + wi) -> getr regs 29 = zw (P0 + wi) ->
    getr regs 22 = zw (P0 + f_out f) -> getr regs 13 = zw (P0 + f_out f) -> getr regs 5 = zw (Z.of_nat n) ->
    (1 <= n)%nat -> Z.of_nat n < 2 ^ 17 -> 0 <= wi -> wi + Z.of_nat n <= ON -> x_beg X <= f_out f -> f_out f + Z.of_nat n <= ON ->
    let f' := cpn_bk X n f in
    exists R m', msteps s6u_segs (mkst regs hd m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f')
     /\ getr R 22 = zw (P0 + f_out f') /\ getr R 13 = zw (P0 + f_out f') /\ getr R 1 = zw (P0 + f_out f')
     /\ getr R 6 = zw (P0 + wi + Z.of_nat n)
     /\ (forall k, reg_in k [1; 5; 6; 7; 13; 22; 29]%bv = false -> getr R k = getr regs k).

Definition wleg2_bk_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin 0 ->
    getr regs 5 = zw P0 -> getr regs 7 = zw P0 ->
    getr regs 13 = zw (P0 + f_out f) -> getr regs 9 = zw (P0 + f_out f) -> getr regs 29 = zw (x_wnext X) ->
    1 <= x_wnext X -> x_wnext X <= ON -> x_beg X <= f_out f -> f_out f + x_wnext X <= ON ->
    let f' := cpn_bk X (Z.to_nat (x_wnext X)) f in
    exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x4ac)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f')
     /\ getr R 13 = zw (P0 + f_out f') /\ getr R 1 = zw (P0 + f_out f') /\ getr R 9 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [1; 5; 6; 7; 9; 13; 29]%bv = false -> getr R k = getr regs k).

Definition w3_bk_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) ->
    getr regs 29 = zw (P0 + fidx (f_from f)) -> getr regs 1 = zw (P0 + f_out f) -> getr regs 27 = zw (f_len f) ->
    0 <= f_len f < 2 ^ 17 -> x_beg X <= f_out f -> f_out f + f_len f <= ON -> srcb_ok ON (f_out f) (f_from f) (f_len f) ->
    let f' := copy_tail_bk X (copy_while3_bk X f) in
    exists R m', msteps s6u_segs (mkst regs (if f_len f <? 3 then ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x664)) : word)) m s6u_rom)
                        (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 22 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [1; 5; 6; 7; 9; 13; 22; 23; 27; 29]%bv = false -> getr R k = getr regs k)
     /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
End Stmts.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 : Z}.
Context {LFX DFX : Z}.
Variable C : iff_pre_w s6u_segs LFX DFX ROD6_LO ROD6_HI IMG6_TOP mem sp ra s c r ZP S I0 P0 P0.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6 sp ZP S I0 P0 P0 X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV s6u_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrU.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 160 < 2 ^ 63 := proj2 (ifp_sp C).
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
Local Ltac kr_destr HK := destruct HK as (K2 & K10 & K11 & K12 & K21 & K28 & K30 & K31 & K8 & K18 & K19 & K17 & K20 & K24 & K25 & K26).
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.

(* a back-mode source byte: the live output byte *)
Lemma src_read_bk : forall SV m ob j a, MEMI SV m ob -> 0 <= j < ON -> a = P0 + j ->
  exists bs, rdn s6u_segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = arr_get ob j.
Proof.
  intros SV m ob j a HM Hj ->.
  apply (bytes_read s6u_segs m P0 ON (arr_get ob) j (MEMI_out SV m ob HM) Hj (MEMI_ob_b SV m ob HM j Hj)).
Qed.

(* ---- wlegA: op bytes from the window, one byte a trip ---- *)
Lemma wtripA_bk : forall SV m ob w i k regs,
  KR regs -> MEMI SV m ob ->
  getr regs 6 = zw (P0 + w) -> getr regs 29 = zw (P0 + w) -> getr regs 22 = zw (P0 + i) -> getr regs 7 = zw (P0 + i) ->
  getr regs 5 = zw (P0 + i + 1) -> getr regs 1 = zw k ->
  1 <= k < 2 ^ 17 -> 0 <= w < ON -> 0 <= i < ON ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x438)) : word) m s6u_rom)
              (mkst R (if k =? 1 then ((waddr! (AddrU.f_inflate_fast + 0x46c)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x438)) : word)) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get ob w))) s6u_rom)
   /\ KR R /\ getr R 6 = zw (P0 + w + 1) /\ getr R 29 = zw (P0 + w + 1) /\ getr R 22 = zw (P0 + i + 1) /\ getr R 7 = zw (P0 + i + 1)
   /\ getr R 5 = zw (P0 + i + 1 + 1) /\ getr R 1 = zw (k - 1) /\ getr R 13 = zw (P0 + i + 1) /\ getr R 9 = zw (P0 + i + 1)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 22; 29]%bv = false -> getr R q = getr regs q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IfBk5 ()) [] "#,`2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1S1ApB1000g004ZQ12!s%%g005nQ!tK$6ZS1B!tB$!t:&CO1S1DQ1>O2S1Eg007?S1Fp,2spp,2ZPp,1Sp,2I0p,2P!s'%g008Np,1sp,1cp,1rO3S1Gg009]S1Hp,1s!un$;>S1I!s4+<`S1Jp,3LFXp,3DFXp,1Sg00>3!sI%O4S1KQ!sI8?T!sI,Lf0O<S1Mg00A6g00BES1Np,3mem!u&$g00CW!ui%Dop,1cO1O2S1O!uB/P0f7f6f5O:g00FOS1PQ!vs$FiS1Qf2g00H0S1RQ1Dg00HSS1S!vO$B!vR+TO1S1Ug00I1S1Vg00IMS1WQ1DQ1UO2dO3O2g00J0S1Xg00K:S1Y!tE%5O2O1O3Q!t@$Q1Qf3Q!t6$Q1SQ!w]&B!t7/ZO1S1[!s2%\Q1VQ!t4&\!t4&Q1XQ!t&'6O2O1S1]!t,/4!t,-!t&%!x]$^!sx%_!sx-_!sx+!sg05!sg-!t[$`!sZ-`!tT67!uX36!sh-!tK$a!sh-a!sh0!sk+8O2!sV$7O1!su37!su-7O1!sr-!sV'!sw'f8O1O3g00KWS1bg00L2S1c!sN'f9!wj$LNS1df9g00LjS1e!vG'!wE&f!w^'!}B$gO1S1hO2S1iO2O2Q1bQ1cg00MGS1jf<O2Q1df<Q1OO2O2S1kQ1kg00MefAf@f?f>!uU+!|y$lf9f1g00OBS1m!}]$lO2O8g00O\S1nQ10Q!~0%oQ1o!t:$PQ1?Q1oO1S1pg00P6S1qQ1NfA!wF/?!#3{%Q<S1rg00Q[S!|I%g00R:Q1of0O2S1t!vr&2g00R\S1uf0!s]$SYS1vQ12f@f?O3S1wO3O2i202bspB0120!vT$U1Q!}'0!~f%!|o0B!ul$:f?f2O=!vI%Q1jQ1w!vE$Q1w!w1'6Q1<!w4%xO1S1y!vy,!sV$!t[$Af@O3S1z!sb&zQ1yO2Q1nQ1E!s%$bg00V?S1{Q1Ng00WHS1|p,2fxf?!yE$=!t;-6!{p'6!}$1!s/+!s%%8O1S1}O1S1~O1!s$'S20!s3,!s;,1Q1VO3S22fDg00XOS23O5Q!tQ'0g00Y`S24!#3k$Z@S25f@!zn,!tp4B!ty3!tD96!tD&7Q22n010!s#$20!#8K$Z]S28fD!y0/AO2S29!xT$[eS2:Q1rQ1sO1!w&&CfBO3S2;O2O3Q23O5O3!wM$M!z:'!}5$0!}5'U!tL&<O2S2=!}v2B!}v1S2>!ss&!sm4\!sm&?O2S2@Q!sO=_!sO&!u<$B!t>&29!t5,S2CO1S2D!sg;`!sg&EO2S2FQ!sO=a!sO&GO2S2H!t8'C!#4?2!sa7!#4B'O3S2IO2S2JQ1Xg00\bS2K!xc/!sj@BQ1TO1S2L!sr+MO2S2N!u'>SQ1}!sT+OO2S2P!sT&4Q1DO1S2QQ1PQ24g00]?S2R!zU$^LS2SQ2QQ2IQ!s/&G!s/'<!s/'E!s/'O!s/'M!s/'A!s/'?g00^lS2TQ2QO1O3!s$1S2UO2g00_LS2!to$W!u8,2f!x&$XQ1QfAf1O2O3!#@P$i211qpB1121O2!s$5i221RpB0122O2f0!#35%2;!#3%%!{9$DfCO3Q1y!tK%l!#4bCGfFfEf?O;!tj$bQ!sG$P0g00a;S2YQ1=f0O2S2Z!t3%2Z!{W'!#8B%!t6$aeS2[!uV$AfHf1!|~$b>S2\Q1@!v9$1!uV'31x!uV$3fAQ!#BPAQ1GQ!#B8&Q!#B3&Q1KQ1LfBO<!y&0C!y&'f!x}&]O2Q1X!t-$!z54C!#>_0!|Q$^!y_+_!s`'ZP!s`@!sX,`!sX&1S!t9C!{H$a!s_+bO!#?,+I0g00b`Q1G!#3F&c!sr>BQ2^O1!so+d!so-!x&$d<!so-e!tcA[!so-f!so$g00eW!sg%1S2g!seAB!#A[$2h!sm-i!t^&KO1S2j!u>AhO1S2kO1S2l!sd&m!sd&LO1S2n!sd>9!t?+o!u-'g4S2p!#@Z&2q!u1A}O1S2rO1S2s!sn&t!tI&fO1S2u!sd>~!tI+v!sY&!uD%!u?$wO1S2xO1S2y!si;h!sd&z!sd%2lO1S2{!t}@!x`0|!ug+RS2}g00h0g00i=Q!ut&!|H+O3!s9'!x{%~!t2Aa!t2,30!tj&}Q1K!sk031!xAA!sk/2!sk,L!sk13O3!tU<L!sh-4!w#,!xE%35O3!#5u6!s$'!#A[-Q1{Q1N!#?~'EQ22fJQ!#@:0Q24Q1>Q25fF!t4+2Q!#?J5Q28fJ!#?E-GO2S36O1Q!#?@3IfH!ts$!#?=:!#>}3HO!#>}037!w&/2@Q!s72!#>M&36!s],S38O1S39!sO0FQ!s72!#=u&38!t?/!sI0!u[$2K!v-/!sH2N!s|3P!s7%2QQ!#;0'!#;#$G!#;#-!#:z<!#:u'B!y',EQ!#7n?FQ!#7S?FQ!#7@>FQ2bO2Q!#6d3FQ2dO2Q!#633FQ2fO2Q!#5d3FQ2iO2Q!#5<3FQ2mO2Q!#4n3FQ2oO2Q!#4I3FQ2tO2Q!#3{3FQ2vO2Q!#3P3FQ2zO2Q!#3:3FQ!~z$!~F4FQ!~-$!}q4FQ!}Y$!}D1FQ!}+$!|wE!so-G!wTAG!wT@G!wT:G!wT:G!wT:G!wT:G!wT:G!wT:G!wT:G!wT:G!wT:G!wT:G!wT:G!wT7G!wTG!#5K=IQ22fN!#5K;J!#5KDN!#5K-KO2S3:!#5K6MfL!#5KPL!#5K2;!v-/2@Q!s72!#5K':!#5K-<O1S3=!sO0FQ!s72!#5K'<!#5KCJ!#5K>!s|1P!s7%!#5K4K!#5KQ0!x\,I!|VAJ!|V@J!|V:J!|V:J!|V:J!|V:J!|V:J!|V:J!|V:J!|V:J!|V:J!|V:J!|V:J!|V7J!|VI!sm-K!w3@K!w3:K!w3:K!w3:K!w3:K!w3:K!w3:K!w3:K!w3:K!w3:K!w3:K!w3:K!w37K!w3E!#4a=MQ22fR!#4a;N!#4aDR!#4a-OO2S3>!#4a6QfP!#4aPP!#4a2?!v+/2@Q!s72!#4a'>!#4a-@O1S3A!sO0FQ!s72!#4a'@!#4aCN!#4a>!s|1P!s7%!#4a4O!#4a\M!|5@N!|5:N!|5:N!|5:N!|5:N!|5:N!|5:N!|5:N!|5:N!|5:N!|5:N!|5:N!|57N!|5G!sk-O!vk:O!vk:O!vk:O!vk:O!vk:O!vk:O!vk:O!vk:O!vk:O!vk:O!vk:O!vk7O!vkC!#3x=QQ22fV!#3x;R!#3xDV!#3x-SO2S3B!#3x6UfT!#3xPT!#3x2C!v&/2@Q!s72!#3x'B!#3x-DO1S3E!sO0FQ!s72!#3x'D!#3xCR!#3x>!s|1P!s7%!#3x4S!#3x\Q!{m:R!{m:R!{m:R!{m:R!{m:R!{m:R!{m:R!{m:R!{m:R!{m:R!{m:R!{m7R!{mE!si-S!vQ:S!vQ:S!vQ:S!vQ:S!vQ:S!vQ:S!vQ:S!vQ:S!vQ:S!vQ:S!vQ7S!vQA!#3>=UQ22fZ!#3>;V!#3>DZ!#3>-WO2S3F!#3>6YfX!#3>PX!#3>2G!v$/2@Q!s72!#3>'!#[<,S3HO1S3I!sO0FQ!s72!#3>'H!#3>CV!#3>>!s|1P!s7%!#3>4W!#3>\U!{S:V!{S:V!{S:V!{S:V!{S:V!{S:V!{S:V!{S:V!{S:V!{S:V!{S7V!{SC!sg-W!v7:W!v7:W!v7:W!v7:W!v7:W!v7:W!v7:W!v7:W!v7:W!v77W!v7?!~b>YQ22f^!~b<Z!~bE^!~b/[O2S3J!~b7]f\!~bQ\!~b3K!u~/2@Q!s72!~b+!#XS,S3LO1S3M!sO0FQ!s72!~b+L!~bDZ!~b?!s|1P!s7%!~b5[!~b]Y!{9:Z!{9:Z!{9:Z!{9:Z!{9:Z!{9:Z!{9:Z!{9:Z!{9:Z!{97Z!{9A!se-[!uu:[!uu:[!uu:[!uu:[!uu:[!uu:[!uu:[!uu:[!uu7[!uu=!~->]Q22fb!~-<^!~-Eb!~-/_O2S3N!~-7af`!~-Q`!~-3O!u|/2@Q!s72!~-+!#Ux,S3PO1S3Q!sO0FQ!s72!~-+P!~-D^!~-?!s|1P!s7%!~-5_!~-]]!zw:^!zw:^!zw:^!zw:^!zw:^!zw:^!zw:^!zw:^!zw7^!zw?!sc-_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[7_!u[;!}R>aQ22ff!}R<b!}REf!}R/cO2S3R!}R7efd!}RQd!}R3S!uz/2@Q!s72!}R+!#SR,S3TO1S3U!sO0FQ!s72!}R+T!}RDb!}R?!s|1P!s7%!}R5c!}R]a!z]:b!z]:b!z]:b!z]:b!z]:b!z]:b!z]:b!z]7b!z]=!sa-c!uA:c!uA:c!uA:c!uA:c!uA:c!uA:c!uA7c!uA9!|v>eQ22fj!|v<f!|vEj!|v/gO2S3V!|v7ifh!|vQh!|v3W!ux/2@Q!s72!|v+!#Q2,S3XO1S3Y!sO0FQ!s72!|v+X!|vDf!|v?!s|1P!s7%!|v5g!|v]e!zC:f!zC:f!zC:f!zC:f!zC:f!zC:f!zC7f!zC;!s_-g!u#:g!u#:g!u#:g!u#:g!u#:g!u#7g!u#7!|B>iQ22fn!|B<j!|BEn!|B/kO2S3Z!|B7mfl!|BQl!|B3[!zQ0@Q!s72!|B+!#Nj,S3\O1S3]!sO0FQ!s72!|B+\!|BDj!|B?!s|1P!s7%!|B5k!|B]i!z%:j!z%:j!z%:j!z%:j!z%:j!z%7j!z%9!s]-k!te:k!te:k!te:k!te:k!te7k!te5!{f>mQ22fr!{f<n!{fEr!{f/oO2S3^!{f7qfp!{fQp!{f3_!yu0@Q!s72!{f+!#LJ,S3`O1S3a!sO0FQ!s72!{f+`!{fDn!{f?!s|1P!s7%!{f5o!{f]m!yg:n!yg:n!yg:n!yg:n!yg7n!yg7!s[-o!tK:o!tK:o!tK:o!tK7o!tK3!{2>qQ22fv!{2<r!{2Ev!{2/sO2S3b!{27uft!{2Qt!{23!#u[/2@Q!s72!{2+!#J&,S3dO1S3!#i}/2FQ!s72!{2+d!{2Dr!{2?!s|1P!s7%!{25s!{2]q!yM:r!yM:r!yM:r!yM7r!yM5!sY-s!t1:s!t1:s!t17s!t11!zV>uQ22fz!zV<v!zVEz!zV/wO2S3f!zV7yfx!zVQx!zV3g!zV3g!zV9!#Gb,S3hO1S3i!zV3i!zV9h!zVDv!zV?i!zV3i!zV8w!zV]u!y3:v!y3:v!y37v!y33!sW-w!so:w!so7w!so/!yz>yQ22f~!yz<z!yzE~!yz/{O2S3j!yz7}f|!yzQ|!yz3k!yz3k!yz9!#EB,S3lO1S3m!yz3m!yz9l!yzDz!yz?m!yz3m!yz8{!yz]y!xq:z!xq7z!xq1!sU-{!sU7{!sU,!yF>}Q22p+01C!yI<~!yID!sf%!yL,p+01@O2S3n!yO6p+01Bp+01A!yUP!sX%!yX2o!yX3o!yX9!#C4,S3pO1S3q!yX3q!yX9p!yXD~!yX?q!yX3q!yX7!vN$!y[]}!xl7~!xl,g00ii!v^$!ty,g00jKS3r!sW$2!sC13Q25!sU2O2!s:&!$9N,Q24Q!sg/!$y$+!z->p+01E!z1&!$eb8f!y|?J!y|2GO2S3s!y|:Ip+01HO3S3t!z#RHO2S3u!z&1v!z&3v!z&9s!z&/wO1S3x!z&3x!z&9w!z&Cp+01!$em?x!z,3x!z,;!$epR1!xV,!$>_+3S3yg00jnS3zg00kOS3{g00l]S3|Q1N!wJ$g00miS3}!s`$g00o3S3~Q12Q2SQ12!w8$!s1&+01G!s<8F!s1,E!s1%!xR,H!xt%3Q2TQ1!v0$!s$,g00oPS40O3g010]S41g011fS42O4S43O3S44g0130S45Q2Vg014>S46g0150S47Q47g016>S48!yr$!s%~!zw$O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1Q!u{%4WO1S4X!{C$4Yg017LS4!#\V+1S4[O2S4\Q4Z!$vG$4]O4S4^Q2SQ3{Q!w-$Q46Q!v|$!sz'XO1S4_!t2,_O1S4`!t2%aQ!sx%bQ!sp%c!sp%g018ZQ4YQ1j!v]'Q!wm+4`O1S4dO1S4eO1S4fO4S4g!tQ/g019hS4hg01:!u4%!w0$ig01;!#En$!wE$j!ts&!sr%kQ4Z!$tt'!|<$S4lO2S4m!ud$jO1O4S4nQ2TQ3{!|+$4oO3S4pO3S4qg01=6S4rQ1fQ2xO2S4sQ1d!u6$fO2S4t!%'X&xO2!s?'e!sS,uO2!}b%S4v!s/'w!%8B&!sg$xg01=^S4yg01>:S4z!sc%f1O3pB0000i242Ha!~0$4S4{Q4xQ4y!si&!t-,!~j$4S4|Q!tz%4jO2S4}Q!to+4j!to2!sH%~!to+50!s/'1!t2&!tZ%4j!tZ,!tT&52!tT1~!tT253!tT&1hO2S54!tT,1h!tT,i!tI,5!s/'6!tI01h!tI57!tI0!sk,!tI'8!tI&2lO2S59!tI,2l!wh3!sH$:!tT,;!s/'<!tT02l!tT5=!tT0!sk,!tT'>f1Q1mg01>^g01?D!x^'O2Q4teS5?O1S5@Q5;f4Q!s3%AQ55f7!s3&BQ50f:!s3&CQ4vp-0!%LT%2Sg01?eS5Dg01@QS5Eg01A=S5FQ12g01AfS5GQ12Q49O2S5HQ!s?$Q!s:%!#4a&!s6+sO2S5IO3S5JO3S5Kg01BOS5LO2Q2TQ5D!{v$5MQ10!s3$g01C;S5N!t9%CYS5OQ12f2O2S5Pf1g01D7S5Q!#7y$4S5Rg01DUS5S!s8$g01E3S5Tg01EWS5U!s;'FBS5Vg01FaS5WQ5Wg01GAS5Xg01GaS5YQ!sQ&Q5VQ!sG$Q!sB$HES5Z!sB;iS5[!tt%ITS5\!uc$jO2S5]g01J7S5^g01J^S5_!sA$!%G2%2S5`O4g01KAS5aO7S5bg01KaS5c!t77f4O6S5dO7S5eQ2\Q5WO1Q5T!sQ7Q!ty9Q!tt$Q!td$LES5fQ!t_&7O2S5gO4Q!tU%h!t,,!sn@!u_%fO2S5iQ!uZ$LlS5j!sB$!s+%gQ5`O3S5k!sS'!#A+'5lO3S5m!tB&O8O8g01MO!t=,XO2S5ng01N1f0f2Q1mQ24g01NcS5oO2S5pQ!%<j%1OCf0f2O2Q5oO3dg01Oo!wI%f1O3O4S5qi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!}7$8i294__x!#@v$9i2:4__p!sB%:S5r!|<,1!%H/%f!uW$s!zh%t!~e%!s:%u!sG$f!#Dx$f2f3O2S5!#Wi,S5w!~;-!~A'8!s+$9!s+$:S5xf0Q1dp+01TQ1OO2!s0$!#Fl+p,3HP0O5i2;7__arith!uL$;i2<7__sat39!s7$<i2=!s7&7!s7$=i2>!s7&5!s7$>i2?!s7&3!s7$?i2@!s7&2!s7$@!s='A!s=&4!s7$A!se'B!s=&6!s7$B!t5'C!s=&8!s7$C!t]%Q1cg01PNS5yQ43Q4]O2S5zQ!s4&\O2O2eQ!#Dc+!s<$^O4eS5{Q3zQ3{Q44Q4cQ4pQ4sQ4wQ4{Q4|Q4}Q51Q52Q53Q54Q56Q57Q58Q59Q5<Q5=Q5>Q5@Q5;Q5AQ55Q5BQ50Q5CQ4vQ5rQ!w5-S!w5+S!w5+F!w5'!w&%!u@%!u]%!uz%!v?%!vK/!v@/!v5/!v&2Q!ur,b!ur8c!ur$|!ur-gQ4og01QXS5}Q12Q3s!zU$nQ!%RN/pQ1q!so&KQ1Xf1O1!#7R'4Q!%Q|+Q!%Qw$!#Gn+J!tJ$O3S5~O3!#In%0O2i2D1z!s3$Dfw!#LM&jO2g01R6S60Q3sO1O6!tV?!#Nq%Q5yQ!#I|$EQ!#Iw<H!#J5?!#J&+Q3t!#Ih6Q40O3Q41Q42O4S61Q4YO!#7V$!u~B5yQ61Q4fO2!ut/!w]4gO4eS62!w]-!#Cu'Q!w]%1Y!uY%!%:L'S63!s>$!%V:$1RWS64f0!#Aq&iO2S65!tr%3S66!w1%!sr&!s`-f0!sH&7!sH&!{lj!#57%!#=9%!#=4&Q!#<|$!u4$8Q!#<c%!#:-Xgg01S7S69Q5l!#9{&6:!#;&CY!t9VlQ5^Q!#;1+6;Q!#<[93O6S6<O7S6=!#;TI!#;8'\!vL$!%?p'3S6>Q69Q5]!tD+?O8O8Q5nQ5q!~M$!#3C$!#5z$!x'%8!#9U$!#9R&!xM'!#SZ'6@!#9d&!s9%f1O!#AP$6A!zs'Yf!tT-!y0&B!#9R9:!#5:'R!#Fd$+01Rf=!||$O4!#51q64Q63Q65O2S6Cg01S^!s6%!znH!#K7%!{z$D!#K7,i!#H>'65!#H3'6E!s/'F!#K+0i!#H336G!#H3/!sk,!#H3%6H!|996E!|9$5Q5CQ50f=!#Gm$6IQ4v!|C7!|9F!{=96;!|SCQ5fg01TAS6J!s7$iQ15Q1gO1O3!z7+KO7S6L!{7,!|QW]Q5^Q6>!sz&!sSA6>Q5fQ!t_,=O3S6M!#C{&7!{kCQ!#B3+!{M&0O2S6NQ1df0!zg$S6OO2S6P!#BZ'Q1Yf1!#6X-Q!y/%6Q!xB$!xD08f0p+01Up+01KO!#@_$;i2E!#@'$41!s7$E!zt%!{--!{^Zi2F!t#&0!s7$F!t,%O3S6RO6g01TdS6SQ4jQ63O2S6Tg01V2S6UQ63!#@_k!zQX!yHc!#5g'6!s%gxO!%f646V!s;5!sE/WO1S6XO2!zyT!#K}'!si%YO2!z{LS6Z!sn$!zZ'6XQ!zK/Y!zK3S6[!zN%R!#6u$!zN&!yS%!ye-!z=ZO2S6\O6!#8l%!#E/%mO!s1+!#]4%2O3S6]!#@c3nO4eg01WD!#@b$O2S6^O6!s$%g01WeS6_!sW/!#_-%^Q4qO3O4S6`eQ6`g01Y2S6aQ3{!t/,JQ61O3S6b!s['n!s/'!#_u'c!sv,!#^w'O3O3S6cO3S6df0O4Q!tO+JQ61Q6dO4S6eeQ6eg01ZFS6f!#iU%!#iR$FQ!v1%g!#mC1IO2O1S6h!#jC-!sX+?O2S6iQ6hO3S6j!sG6AO2S6kQ1XQ3uO1S6lO3S6m!sO6EO2S6nQ!sG%o!sG6GO2S6pQ3vO3S6q!sG6IO2S6rQ1Xp+01G!#>S$s!sN6tO2S6tQ2uO3S6uQ4yO2S6vO2S6wO2S6xO2S6!s:$z!#>5$CQ6fQ6jQ6zp+01B!s4$mQ6yp+01A!s4$oQ6xp+01@!s4$qQ6wf~!s1$sQ6vf}!s1$uQ4yfKQ1VO4!s$/!tn,!w?%!#If'F!#If=I!#I|?!#Iq+Q5~!#IfE{Q4Y!xR%|!xR/6iQ!s72k!to&6{Q4a!sX%}!sG0nQ!s72p!sX-b!#q12!wr$!sD'k!sD4t!sD-]!sD&4y!#pw0S6~eQ6~!{7$aQ6{p!#LZ'1!#JW$[oS70O2S71g01]=S72Q12Q70Q1UQ4YO4Q2SQ71Q!s=,\!s=9_Q4a!s=6`!s=9aQ4b!s=6!#=H$Q4k!sB52sQ4]O4Q2TQ71!wt1O3S7!s'$4eS75Q74Q6f!#=s'!xq$O2S76Q1d!x~%4uO2S77O2S78!sN$!sQ'+01JO2S79!#FW%J!sQ&:O2S7;Q1bQ!sW5IO2S7<!sW&IQ4~O2S7=O2S7>!sQ3HO2S7?!sQ&H!#?r$7@O2S7A!sQ/!#SC+K!t`%3S7BO2S7CQ1dQ7BQ1yO2S7DO2S7E!}S%7FO2S7GO2S7!t3$!tc$JQ6fQ76Q77!#>I~!#>ID!#aRK]!#N#07K!#CrGdQ1jf0O2Q5s!#C-1,2P0!#Ya%!#;_qS7L!vro!s%%2SQ5DQ5E!#j//4!z:$MQ5KO3Q!#im17N!#S_+N!sY$!#iO$f!s6+!s+/OQ1!#as$7Of3Q!#iz+7P!s51Qf3Q5PO4O4!#K=Y!xSG!#gj$gO2S7R!#B9G7RQ!#hJ+ZO2S7S!#B4'!#iP`!#T2&7SO3!#K@05Q2w!w/%T!tr'!{/IgQ5fQ!s[+S7UO8S7V!#TmG9i2G4__x3!s4$!#oj$!#gO02O2Q1d!%}F$!#Qw%Yf1!s=$4u!sB&!#4f%W!#g=?GS7X!#Dl$VQ1O!#@\+!|A$1!#b|rO4S7YQ6fQ7;Q7I!s/$9Q7:!#\_~!#SB^7KQ6<!x_-!#4;D!#lK%7Z!#Yw&!ww'0O2S7[f1!#4Q3!#kc%7\!#Y@'W!#gT'W!#8I%!wKq!w4r12Q!#vy+!#3z6Pf!#4C'O4!s201!#3y-]!#3pZd!}?G!#3;%9O2S7^!#3;'S7_!#3>_7^!#3321;!#33$`!~V+a!yU,U!#`MI9!#`S02Q1bf!~2$0!~N%S7b!~@&~O2S7cQ!~CB:f0!#?g+WO2Q1O!yu,p,3HON!~Hwd!~?$8Q7HQ!~T&>Q7G!s/$<Q7=!#<'k7ZQ!|M-V!|M+V!#By$!|M~!|Mt!{lE!zpE!z0-!#:@F!zh'!zZ[7bQ7cQ7c!z@MV!z@+V!#9b'!z@w!z$$AQ7F!s/$?Q7@!#9_~!#9_G!#m',!#9CJ!#9@+6N!#96;!{d+U!#kM'!#b|%!{d~!{df!#i]l<Q6K!#=A,6!v|Sf1Q6O!#Ap$1!$6o28!{&0!#QV$!w%$!w0~!z~'EQ4y!s/$CQ7DfvfuO4!#Xl'S7e!#Xm,!#?Q%g01]]S7f!#Xo%G!#Xo=J!#Y,?!#Xz+Q7B!#XoD7gQ4WO2S7!$;C%7hQ4uO!$\E&!#R5&7fQ7gQ4XO2S7!#q1%7i!sO>_O2S7!$=k%7j!sO>`O2S7k!sO&kQ4~!sO;dO2S7!$;l%7lQ!&UU,!sO2eO2S7m!sO&mQ!&R'%!#YR0S7neQ7neg01^gQ7g!#YK&3Q1!sD$oQ72!s4%Q4WQ4u!#Wy%!s=/X!s=9_!s=9`Q4~!s=6dQ1i!s=6eQ1yO4S7pQ2TQ7oO1S7q!#Y%0rO2S7seQ7sQ1VQ4yeQ4yeg01`6!yV&H!yV>K!yl@!ya,!#Ws+L!|9&!yeDQ7qO2S7teS7uQ7tQ6fg01aES7v!#f'%N!tn&I!tn>L!u+@!ty,!tn,M!s]$!tnFS7wQ72g01bSS7x!$8]$c_S7y!$In&!#|`'7zQ2VO4S7{O4S7|Q1bQ!u;-!sm$Q!sh$Q7yQ4a!sc2}!sc&~O4S80!sc?}Q5oO4S81O4S8!zf%S83O2!$+j+!#OC&LO2S84!#9K%7[!{\$!$V`/MO2S85!$8l,86!#u['012DQ6f!|9&84O2!sf&84!sW,!#};$87!#K1~Q5R!#8zC!$@>D!#],Pk!#IL&88!#AePS89!u:-tQ!$=#%jQ5v!$<fC8!#=t+Y!#FZ'!x<-!$8Wy!x%G6DQ6FQ6GQ!$$tHQ6I!x;0!#PI<7P!#P7;8;!#P7Z!$1#85O6!xjB`Q5fQ!#PD'S8<!#\\k^!#\\$!#[l+8!$2SJmQ5^Q!$%H'S8>!zNPG!zT'?!wS01bf3Q1d!#\7$S8@O!#\H+3!#\H%S8AQ1cQ5w!$-h0!#\I7!z~'B!#Is-\!#Is'\!{%+O!#\\%6!{%-!$%uk!s+$!$%j&4!#4X&jO2Q60Q84!$>`$!$+3+Q5yQ7wQ4YO2S8C!$=5$!#59'C!#591O2eg01dkS8DQ7wQ7zO2eQ24p-0g01f6S8E!#7D&{O3g01fSS8F!#7e,g01g]S8G!sL-S8HO4Q!sv%8HO!$h8-101eQ7|eQ6fQ80Q83!#8%4KO2S8IQ!#8%'87O2S8J!#7]3IO2S8K!uM'I!#7`3!#iPl89Q!#4o,X!#4o'X!u&,!#4oxS8M!#4r|Q8?Q!{>1[!{>+[!uP+N!{>~!{>0S8N!{A&I!$UW$8O!{D$IO1S8P!{G9aO2S8Q!sU&R!{J,Q!{J4S8Se!zP&7}!{H+Q!{C,~O3Q!{>0Q!{9,~O3S8T!{9,T!{9580!{9%2Q4y!{9&!{&+8J!u2-!#?v+UQ!$T2&h:S8V!tI&OQ1X!&uQ$1i:Q2K!#yB'!$H3$S8WO4Q5o!%$|$!{z-bQ8KQ8L!#I}$!t&'Q!s}+NQ1X!vj$!$Ht,5oO3S8XO2!yz~1!#rs97M!#r|&HQ5IO3S8Y!#rv'!#sE7;O2S8ZQ5J!#sE3O3!#<m'!#<F\bQ!#;YF!#:y-!#BkD!t9988Q8>!#]A$!#;4N!#;$-Q5sQ8@O2Q8A!#y,%!#Oe&!|-&f3f4O2S8[!{y,[!{y4!#;?1!#;E7f0!~o;!#5G%!~u~!~u%!|d$UQ8X!#7tk!$NJ3!#Bu$!yP,!#GkE!$N%&!x-;Q8Uf!$@8$!#8Zkg01iZ!~++8I!$qM'8MQ8Ng01jog01kZS8\!sA+!$gl+1!#[;'!#41-]g01l4S8^!#Ss%8\g01lYS8_!$\>$m9!sq,!sd'!'+I$!sj,`!sI48`O<!wt~!wtOl!wtJ]!wtsO4Q1!&wY%Q84Q!&wH/Q84Q8_!$z4,8a!#Z$$fxf1g01m[!s_'5Q!&x3$!w/$bO2S8cQ1dQ8b!sl$5Q8aO2S8dO2S8e!#8H%!sG'86!#;=$fg01nBQ8cQ8eQ!se212f!$O%$3!x?+1S8gO2S8hO2g01nkS8iQ8cO1Q8^!#4,&d!s^0d!s=&8i!#HD$0O2O1i2H1y!sH$H!sN&8b!tE$!yS$8bO2Q8dQ8hg01oI!#50,!s%+Y!t20!s19Y!sS'm!$7g$o!$i/$2g020R!#Ih$0O2O4O2i2I1m!s]$Ii2J1n!s1$J!v_$5!tb'5O2Q8aQ8gg0216!{v&!uQ&_!wu$!tT93!sg'_f0O1!#=%%3!{z8OBO<O6f0O4Q8f!$0Et!#<S48ZQ!#<E;7M!#<:A!#{F/!$0^%!$0X64O2f4!#RF,!s2-O4f1Q7O!$0Oy!$[z'_!uq$rO2S8jO3S8k!~S$`!$0]G!#Rw$!sr%8kQ5l!$UG'!#S#E!$2U[8j!tkH8j!#~5,B!#6p'l!tp6!tYWg!vFZ5gQ8!vF/!#@WPi2K4__x4!s4$KQ!~U0!#@P$Yf0f3O2S8mf1O!#o4&YQ8m!#9m+O!#A#-f4!sL%4f!%I9+c!$s#$Q1df3!$s5$4!s\%!#UEEK!$2k$[Q1O!#6~%?O!#eW$!$`d$N!#A+/!#8{ei2L3Hx!#9x$LO2i2M2Hx!v>$M!#3U$O8O4O4Q8OQ!#Lx&8S!#I^>RO1Q!#JG/e!#LJ17}O4!#Lr381!#Lr<81O3S8n!#Lr+n!#Lr52e!#r5'g021[!sp/!#mk$!ss$O2S8oQ7{Q2SQ8oQ7~!s/&81Q2TQ8o!#i%&S8pO4S8qeS8rQ8qg022jS8sp,2fxQ1Ng024<S8tQ4!'7w$4Q2V!s/7TQ24!sy,u!tX$?Q70O1g025KQ4fO!tG$!s;&O!u`$vQ73Q7rQ8pp!#sk;MQ!#kw>!#kl+!#ka+!v,$M!#ka8S8wQ40!#kb$Q21Q1RQ1=!s/$!'J/$=Q2!'J&$S8xp+01OQ23g026VS8yQ4ZQ26O1S8zQ2SQ70Q48!#9v$!s4&l!s=,49!s=,8Q4:!s40;!s4,7Q4aQ4]!#90$70Q4\!s/'b!sW-?!sW,!s=/A!s|0B!s40C!sY9E!sK0F!s40G!s40H!s4,]!s=-J!sK0K!s40L!tB9N!sK0O!s40P!s40Q!s40R!s40S!s4,\!s=-U!sK0VO!y{$!yx$3!s$aS8{Q2Sg027eS8|g0291!#q'&!%<X&f!$P/$8|!{4%}Q1rQ4eO1S8!|{$!#wz11S!$b$T!s%R6WO1S90!$bH>!s$ES9!s'$2!#yx7!s=8_!s=9`Q1SQ!t\$!#y}7SQ6V!sB/p!sK31!%Jb$6Q9!tf&3!so5!wR'!sB749!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=%!$&C0!s$cS9!t7%xQ7z!s/'}!s/-TQ7xO1O3S95!sU%6Q2T!#>o%7xO2O1S97Q95Q!#?,$!s%%70Q12O2S98Q13O2S99Q70O2S9:Q72Q!s4$!s/$8Q13Q7!$_?$2!$$j$O4!#d6,!#6+&9:!tQ%;O9S9<Q6dQ1mQ11g02:=S9=Q10!$j]$2S9>!t#$!s9+Q!sU$O4S9?O2Q1PQ9>g02;LS9@Q1NQ!#@2$5oQ8uQ8vg02<SQ21!#?H$g02=eQ12Q8wO2Q8pO5S9AQ!$kp&8Q9?O3dQ5pg02>ES9BQ14!%2w$4!%3B$!$d3$4f2O1f1f0!%0F'2Yf3f2O!s/&!$nZ$9C!#Fv$!sI,2f1!sI%2f0O2!sc&4f3O1!sA$!%V}%S9DQ9C!sB&4O1!t$$!sB&g02>cf2!tJ%f0n20!#DD&12!s-%0i2N2b!#Rw$Ni2O2b!%=V$O!#T5$S9EQ!uM49DpB112N!s+$O!s+$JS9Ff0Q1=Q2!'EK$1O1S9G!#T,%21!w?%!uM$!sK%O!s1'9GO2O3dO4i2P1HpB212PS9Hf4f3!u/&L!%^N-g02?GS9I!$0k%K!$0k=NQ!#DF>!#D;+!#D0+O!s]$!$0kF9Jg02@RS9KQ9<O1S9L!xL%bQ!'XH&Q!'XC$2A\S9Mg02BjQ73g02D8O2S9NQ9LO!u{$VO3S9O!$jK%!%\O'M!y''P!x7%i2Q1r!w0$Q!u{%EAS9Q!#I9%PQ9JQ9<O4!%ac4KQ!#Ef$PQ23O5S9R!%af,!$k]$!u@$FKS9S!u@&TO2O1g02GSS9UQ9J!se$g02H`S9V!sJ&W!%aF'O!%^#/!%c@/!wk+L!wk>O!x%@!wv,!wk,P!s]$!wkHXQ!w^0!w,5N!w,'Y!#Q&,Q!u3$!v{'QQ9X!v{:L!%e`%Q!v{&Z!v{5XQ!vn%Q9UQ9X!sv&!v\9!%ft@M!t:&!'1P$S9[!%fw-7!%f^%R!$xA1OO2S9\O!%f^8!uw$!'19%S9]!%f^M!'1?29^!$rO-2@Q!s72!%f[&9!&:w,S9_O1S9`!sO0FQ!s72!%f[&9_!t?/!sI0!%f[,!'1B>!t#2P!s7%!%f[7!'1EGS9aO!%me/!{Y1N!{Y>Q!s<8P!{z4!wq,R!s]$!{YHb!{YCP!{Y'c!{Y<SQ9b!{Y:N!zE&S!zE&d!{Y5b!{Y/b!sv&!{Y3!vK0O!vK>R!va@!vV,!vK,S!s]$!vKHeQ9Lf1!vK51Q!#=+$!vQ&Q!vQ'f!vQ<TQ9e!vQ:O!vQ&T!vQ&g!vQ+1!vQ'e!vQ/e!sv&!vQ1!~|AQ!t2&!'0T$S9h!~|7V!~|2SO2S9i!~|:U!tT$O3S9j!ur%k!#3#M!'0F29l!#3#2l!#3#8i!#3#-mO1S9n!#3#2n!#3#8m!#3#F!'0I>!t#2P!s7%!#3#7!'0LGS9o!#3#/!{T+Q!{T>T!s<8S!{u4Q9j!{EFpQ9Lf3!{E86!{E-T!{E'q!{E<W!u2&R!u2>U!uH@!u=,!yz,V!s]$!}`Hr!|k:R!{_&W!{_&s!{_+4!|k'r!|k/r!sS%!|k4!v?47!v?-U!v?'t!v?<X!v?&S!v?>V!vU@!vJ,!v?,W!s]$!v?Hu!v?:S!v?&X!v?&v!v?+5!v?'u!v?/u!sS%!v?0!#4&@U!t0&!'1@$S9w!#4&6Z!#4&1WO2S9x!#4&9Y!tR$!#@$&y!#4#M!'1/29z!#4#2z!#4#8x!#4#-{O1S9|!#4#2|!#4#8{!#4#F!'12>!t#2P!s7%!#4#7Wf!tn$}!#4&D~!#4&/!{B29!{B$9}O3S:0!{9<[!{9&V!{9>Y!s<8X!s1,W!{93Z!s]$!{9G:1!{9:V!z/&[!z/%:2!z/+8!{9&:1!{9-:1!sS%!{92!u`-\!u`&W!u`>Z!uv@!uk,!u`,[!s]$!u`H3!u`:W!u`&\!u`&4!u`+9!u`'3!u`/3!sS%!u`-!}qAY!t-&!'0O$S:5!}q7^!}q2[O2S:6!}q:]!tP$O3S:7!}t$:8!}tN!'0A2:!'oN0@Q!s72!}t':!'q?-::O1S:!'cC0FQ!s72!}t'::!}tG!'0D>!t#2P!s7%!}t8!'0GGS:<!#>u0!zc'^!zc&Y!zc>\!s<8[!{+4Q:7!zTF=!zT:Z!yL&_!yL&>!yL+<Q!%F8-Z!tx>]!u6@!u',!yp,^!s]$!|]H?!{z/?!ty%!{z0!uH3[!uH&`!uH&@!uH+!zd$26O1S:A!{v&`!zw5]O!%jE'!{{7_!u6$O3S:B!{{%!&Ct$O3S:D!$3r+!tc$!tI3!vk+[!vk>^!w%@!vv,Q:!$p4E:EQ8z!v\+E!uh%8}O3S:F!v_<\!v_&a!v_&G!u<+>Q!vW+a!vW5^O2S:H!$OI$:I!v]:`!vb$O3O2S:JO3S:K!tV&!|X%ef0O1Q:Dg02IiS:L!u_$!$9n$!tu3]!tu&!'3g$S:M!tu+?!tu,b!$Nb%!tZ8a!t_$!#@%%:N!tW+012Df0Q:HQ60Q:HO1S:OO6!xC'!v,=:HO1Q!uL%P!v|'9EQ!#d{'7Q:A!#ds&6!#ds27!#ds':A!#ds%!#dn$!#>%&!$$3$6!$$3,6O2dO3Q:AO!$Z:$!t^$1>!vI5_!vI&d!vI&Q!u9+Af!&D=&d!#8h1aO2S:R!vX:c!vz$O3S:S!v[%!#Rn$O3i2R1b!v`$RS:Uf1Q27f0!vZ+!ta-^!ta&c!ta&V!ta+@!#:L+c!tb2`!}L<b!u%%!x9&!#J_$O3g02JES:X!#;|=`!tV&e!tV&Y!#;|6e!tV2bO2S:Z!tY:d!u0$!tY'[!#;yMc!#;y-S:\O1S:]!#;|2]!#;|8!&tO-:^O1S:_!#;|2_!#;|8!&lI-:`!#<#<a!sN/a!#<&4_!#<&2_!#<&:b!#<&Hb!#<&&fAQ6f!}5'!zz-!|`$T!w#/!+@X\AO<S:c!u7,1QfAQ2<O2!u>$S:d!sA3?!sA+e!sA3AO2!v{'!'4B-:fO1S:gO3S:h!sY3EO2Q!sA%i!sA3G!st,!'&<1S:j!sS3I!sS%!wx%!&q11S:k!sU3M!tE+l!sA3O!sA+m!x401QfC!#SU,a!x:5S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:uO2S:vO2S:wf0Q6fQ:cQ:vg02J_!x2[p+01_fAQ2UQ5pp+01Lf9O!yQ$:dQ:ug02L4S:x!xL-Q2QeS:yO2S:z!#=7/_!#=7=b!s<8a!s1,`!#=7&S!#=7E{g02LRS:|Q8{Q:!%'t$1Q:_f=Q:yO!$Ts$>Q:_O2S:}!%iN%>Q:z!|m%!#8D%]!uJ$PQ1>!#f8$!#3]0!'<?1!#;$%RS:~!t+']O2S;0Q1QfB!{Z$f0O6i2S1!$AC$S!va$eQ:tQ!v\/?!v\$;1O2S;2!v\&:{Q!u@%;1!u@/;1O1Q!u5-;2!u52:~Q!tN+?!tN%!tI-hQ:s!tI0A!tI%3O2S;4!tI43!tI'gf=Q;3!vc,gO2S;5!tT,4!{G$!tT'_!vc/:]!vE+;6Q:}!tj&A!tj4iQ:r!tj0E!tj%7O2S;8!tj47!tj07O1Q!t_/8!t_2!tI/E!tI4jQ:q!tI0G!tI%9O2S;:!tI49!tI&!#4H+fO2O1S;;f=Q;9!vE+;;O2!ta,:Q;;!ta+!#9b+fO2S;<O1Q!z74:\!z'7g02M\S;=Q12!so'XQ;<Q:`!$]=&>!#3I$Q1XO2S;>!$S{q!$]23R!$],I!$M]$kQ5iO3Q69!s7'm!$Q6-!$MhF!tV&1!&-3%!$MQ$!|J$?!vl$!s:%Q;?!v\,!vf-3pB!$Ln+!$Lb$o!~>$!%a\rO8!z,&G!z,4kQ:p!z,0I!z,%@O2S;A!z,4@!z,,!%~,$!#a@$`!&2Q,!z<$Bf=Q;@!z<,B!z</AQ;B!z</!sp/a!&%5,;CO2S;D!zN4!#;N$!&~/-;E!zS,Q!zN3DQ:aQ;>!$rt%;C!wx+f0Q;E!#J9&!zYo!%E$>!zV?6>Q69g02N!yo$5g!zMM!zD/f0!&5Q,2Kf0!z15!z'%nO!&+T$!%1fl;DQ6UQ;C!vkl6ZQ!&#@&n!#;<%!u%qO2O6!|,+I!|,4lQ:o!|,0M!|,%FO2S;G!|,4F!#8W/F!#8W1G!#8W=M!tI4mQ:n!tI0O!tI%HO2S;I!tI4H!tI0H!tI2I!tI>O!tI02QQ2Wf;f1g02N\f1Q2U!#BZ$f0O5O2i2T2Hr!z3$Ti2U2r!#Xk$U!%{q0O4O4S;JO4O4i2V3Hms!t+$V!s+$P!s2%i2W4__rc!s4$W!sl$Vi2X4Hinv!s4$X!$gg$n211100001012!s/$0!tB%Pi2Y3Hf!t[%Y!sSEZ2H!+f^$Z!sRC!s+$2!sL'0!sL-123000i2[1e!u-$[i2\4Hsok!s4$\i2]3Hfb!s3$]i2^3Hv!s3%^i2_5Hpin!v#%_i2`4Hsc!$\a$`i2a3Hs!v$%ai2b2K!$=8$b!#X3$[Q3yO1!&Gz,!&gT'!&,2'!&f;,5oQ4hQ!&eJ/;K!$@_'3S;LO3S;MO3S;NQ!&PL1;MQ!&Mj1;LQ!&IE-!sp,!&HQ/2[Q66O!u'%D!s@47!s@+!~uR!%TOZg02OmS;O!#6i76:O6!$h$B!%Xq,!sl;?O6!&FGQ6@g02PQS;!$>/%Q6AQ6BQ!s5'!s+2!%YM4N!%YM'Nf9p+01D!&Et/!#7NN6CQ6RO6Q6TQ6\O6!wl$]O1!&5P2;KO4eQ!&5C+Q!&5>9;NO3O4S;QeQ;QQ!&59$!&5%';KQ6cO3S;R!&4X5;RO4S;SeQ;SQ!&%h'78Q!%~r-!%{%v!%zP4!%Cy$Q!%yy-f!%zm2!%z-~!%z-/:O2S;T!$m/G;TQ5fQ!%y{6!%x7J!s+$GQ!%w&&W!%w&-J!%w&{;UQ!%w&'!%kl-;UQ!%\@'!%X#%Q!%Us%!%T4$8rQ8qQ!$hU+Q!$hP@5oQ!$hP0;VQ!$h+3!$fy1!$f_+Q!$fZ%1O1S;WQ8{Q8}Q8~Q94Q96Q!$Rq$9;O9S;XQ;RQ1mQ!$QQ3!s@$O4S;Y!#gC$9>Q!$QL1!t`%!$Q+/;Y!$Q+$Q!$M=<Q9IQ9JQ9KQ;XO1S;Z!$Ke7Q9MQ9NQ;ZO!$KQ';[Q9P!$#:;PQ9JQ;X!#s\'!$Jn7Q9S!tD&\!#nF&!$Jd%Q9V!s@&]O!$J_H9XQ!u20;[Q!$HzB!tm/!$H`7!te-!$H`%!t]:!#|k5!$HF02Q!$G^+!$D>:9b!u85!$BYA!u8/!$B?7!u8-!$B?%!u84!tL'eQ;Z!$@q,;[Q!$@TB!tL/!$@:7!tL-!$@:%!tL2!vV7h!vV2!$?5'!$;m49pQ;Z!$:V,;[Q!$:9?9r!u&0!$8Q7!u&-!$8Q%!u&4!t:+!$84>9u!t:0!$6L7!t:-!$6L%!t:0!v<7w!v<2!$5J'!$2#4;[Q!$1k?:1!tp/!$0'8!tp,!$0'&!tp2!$0'/:3!sx0!$-C7!sx-!$-C%!sx-!uh6!$-%02Q!$,>+!$%v<:=!tV0!$$E4:?!tV/!#~w%!tV0!s`%!#}:-9GQ!#}e+;^!#}eD:EQ;W!#Mc$!#|>1!#xu/9GQ!#{-7;^Q!#{%4!#zg/9GQ!#z77!#z/:9GQ!#yr,H!#O;%8xQ9G!#O;'9GQ!#wA$2!#wA,!#w#02Q!#vB'Q!#v=4!#u{02Q!#u;+!#qjF2!#qj,:wf0Q!#Od$pB!#O]2!s+$!#OU%!s+$X!#NLGY!sLH!#O@c!tl$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!'2E$bf0O1n10212R12Q01021112[1112J!sN$R!s+$Ui2c3K2!&n|$ci2d3K25!s3$d!tZ+0!u$9i2e3K2!%0|$e!u/7!sS1f3K2!s3%f!sSEg3K1!#D9$g!sSEh3K1!#DZ$h!sSEi3K1!#E5$i!sSEj2K!sR%j!sREk3K3!#P\$k!sSEl3K3!s3%l!sSEm3K!#G8%m!sSEn3K2!tU%n!sSEo3K1!|O%o!sSEp3K1!t$%p!sSEq3K1!s3%q!sSEr2K!tT%r!sR=i2s3HK'!zs$si2t2W!}m%ti2u3Hv!tg%ui2v3Hv!t#%v!{#?2!tG$w2RD!s2$wi2x2Hi!s^$xi2y2Hw!s2$yi2z2Hk!s2$zi2{2H!t7%{i2|2H!|7%|i2}2H!zl%}i2~3H2!uD%~i303H!#L5$30i312H!|v$31i322HM!s2$2i332HK!s2$3i344regs!s4$4i351!tI$35i361!tl$36i371!tk$37i382ob!s2$!y6%Ii392SV!s8$9o").
Qed.

Lemma wlegA_bk_loop : forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 6 = zw (P0 + w) -> getr regs 29 = zw (P0 + w) -> getr regs 22 = zw (P0 + i) -> getr regs 7 = zw (P0 + i) ->
  getr regs 5 = zw (P0 + i + 1) -> getr regs 1 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= ON -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x438)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x46c)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk (FWin w) ob i k)
   /\ getr R 22 = zw (P0 + (i + Z.of_nat k)) /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 9 = zw (P0 + (i + Z.of_nat k))
   /\ getr R 6 = zw (P0 + w + Z.of_nat k)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 22; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H6 H29 H22 H7 H5 H1 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtripA_bk SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H6 H29 H22 H7 H5 H1 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A6 & A29 & A22 & A7 & A5 & A1 & A13 & A9 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get ob w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit_bk fidx from_succ]; exact HM1|].
    split; [rewrite A22; f_equal; lia|]. split; [rewrite A13; f_equal; lia|]. split; [rewrite A9; f_equal; lia|].
    split; [rewrite A6; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A6; f_equal; lia) ltac:(rewrite A29; f_equal; lia) ltac:(rewrite A22; f_equal; lia)
                 ltac:(rewrite A7; f_equal; lia) ltac:(rewrite A5; f_equal; lia) ltac:(rewrite A1; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B22 & B13 & B9 & B6 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit_bk fidx from_succ]; exact HM2|].
    split; [rewrite B22; f_equal; lia|]. split; [rewrite B13; f_equal; lia|]. split; [rewrite B9; f_equal; lia|].
    split; [rewrite B6; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wlegA_bk : wlegA_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem).
Proof.
  intros SV m f n wi regs HK HM Hfr H6 H29 H22 H7 H5 H1 Hn Hn17 Hwi HwiN Hbeg HoN. cbv zeta.
  destruct (wlegA_bk_loop n SV m (f_ob f) wi (f_out f) regs HK HM H6 H29 H22 H7 H5 H1 Hn Hn17 Hwi HwiN ltac:(lia) HoN)
    as (R & m' & Hms & HK' & HM' & A22 & A13 & A9 & A6 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_bk_ob, Hfr; exact HM'|]. rewrite cpn_bk_out.
  split; [exact A22|]. split; [exact A13|]. split; [exact A9|]. split; [exact A6| exact Hfr'].
Qed.

(* ---- wlegB: the same copy, the other loop shape (two heads) ---- *)
Definition wtripB_bk_stmt (hd : word) : Prop :=
  forall SV m ob w i k regs,
    KR regs -> MEMI SV m ob ->
    getr regs 6 = zw (P0 + w) -> getr regs 29 = zw (P0 + w) -> getr regs 22 = zw (P0 + i) -> getr regs 13 = zw (P0 + i) -> getr regs 5 = zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < ON -> 0 <= i < ON ->
    exists R, msteps s6u_segs (mkst regs hd m s6u_rom)
                (mkst R (if k =? 1 then ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) else hd) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get ob w))) s6u_rom)
     /\ KR R /\ getr R 6 = zw (P0 + w + 1) /\ getr R 29 = zw (P0 + w + 1) /\ getr R 22 = zw (P0 + i + 1) /\ getr R 13 = zw (P0 + i + 1)
     /\ getr R 5 = zw (k - 1) /\ getr R 1 = zw (P0 + i + 1)
     /\ (forall q, reg_in q [1; 5; 6; 7; 13; 22; 29]%bv = false -> getr R q = getr regs q).

Local Ltac wtripB_tac R HR Hfr Hms :=
  let HK' := fresh "HK'" in
  intros SV m ob w i k regs HK HM H6 H29 H22 H13 H5 Hk Hw Hi;
  pose proof (src_read_bk SV m ob w (P0 + w) HM Hw eq_refl) as RD;
  pose proof (MEMI_ob_b SV m ob HM w Hw) as [Hv0 Hv1];
  pose proof (MEMI_map_P SV m ob HM) as WP;
  pose proof HK as HK'; kr_destr HK; clear_layout;
  destruct (Z.eqb_spec k 1) as [K1|K1];
  [ lazymatch goal with |- exists R0, msteps _ ?st _ /\ _ =>
      symex s6u_segs fastC6 14%nat [false; false; false] [RVal (EVar 37%nat)]
        [(6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EAdd (EVar 34%nat) (EVar 35%nat));
         (13, EAdd (EVar 34%nat) (EVar 35%nat)); (5, EVar 36%nat); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 256)] NoRegions
        [P0; w; P0; i; k; arr_get ob w] NoVals F0 F0' st R HR Hfr Hms end
  | lazymatch goal with |- exists R0, msteps _ ?st _ /\ _ =>
      symex s6u_segs fastC6 14%nat [false; false; true] [RVal (EVar 37%nat)]
        [(6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EAdd (EVar 34%nat) (EVar 35%nat));
         (13, EAdd (EVar 34%nat) (EVar 35%nat)); (5, EVar 36%nat); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 256)] NoRegions
        [P0; w; P0; i; k; arr_get ob w] NoVals F0 F0' st R HR Hfr Hms end ];
  try side; guards;
  lazymatch goal with
  | |- exists R0, _ =>
      exists R; split; [exact Hms|];
      split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      repeat lazymatch goal with
        | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
        | |- forall q, _ => fr_weak Hfr
        end
  | |- _ => idtac
  end.

Lemma wtripB_bk_22a2c : wtripB_bk_stmt ((waddr! (AddrU.f_inflate_fast + 0x5ac)) : word).
Proof. unfold wtripB_bk_stmt. wtripB_tac R HR Hfr Hms. Qed.
Lemma wtripB_bk_22a98 : wtripB_bk_stmt ((waddr! (AddrU.f_inflate_fast + 0x618)) : word).
Proof. unfold wtripB_bk_stmt. wtripB_tac R HR Hfr Hms. Qed.

Lemma wlegB_bk_loop : forall hd, wtripB_bk_stmt hd -> forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 6 = zw (P0 + w) -> getr regs 29 = zw (P0 + w) -> getr regs 22 = zw (P0 + i) -> getr regs 13 = zw (P0 + i) -> getr regs 5 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= ON -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs hd m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk (FWin w) ob i k)
   /\ getr R 22 = zw (P0 + (i + Z.of_nat k)) /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 1 = zw (P0 + (i + Z.of_nat k))
   /\ getr R 6 = zw (P0 + w + Z.of_nat k)
   /\ (forall q, reg_in q [1; 5; 6; 7; 13; 22; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros hd TRIP. induction k as [|k IH]; intros SV m ob w i regs HK HM H6 H29 H22 H13 H5 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1].
  destruct (TRIP SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H6 H29 H22 H13 H5 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A6 & A29 & A22 & A13 & A5 & A1 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get ob w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit_bk fidx from_succ]; exact HM1|].
    split; [rewrite A22; f_equal; lia|]. split; [rewrite A13; f_equal; lia|]. split; [rewrite A1; f_equal; lia|].
    split; [rewrite A6; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A6; f_equal; lia) ltac:(rewrite A29; f_equal; lia) ltac:(rewrite A22; f_equal; lia)
                 ltac:(rewrite A13; f_equal; lia) ltac:(rewrite A5; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B22 & B13 & B1 & B6 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit_bk fidx from_succ]; exact HM2|].
    split; [rewrite B22; f_equal; lia|]. split; [rewrite B13; f_equal; lia|]. split; [rewrite B1; f_equal; lia|].
    split; [rewrite B6; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wlegB_bk_of_loop : forall hd, wtripB_bk_stmt hd ->
  wlegB_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) hd.
Proof.
  intros hd TRIP SV m f n wi regs HK HM Hfr H6 H29 H22 H13 H5 Hn Hn17 Hwi HwiN Hbeg HoN. cbv zeta.
  destruct (wlegB_bk_loop hd TRIP n SV m (f_ob f) wi (f_out f) regs HK HM H6 H29 H22 H13 H5 Hn Hn17 Hwi HwiN ltac:(lia) HoN)
    as (R & m' & Hms & HK' & HM' & A22 & A13 & A1 & A6 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_bk_ob, Hfr; exact HM'|]. rewrite cpn_bk_out.
  split; [exact A22|]. split; [exact A13|]. split; [exact A1|]. split; [exact A6| exact Hfr'].
Qed.
Lemma wlegB_bk_22a2c : wlegB_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) ((waddr! (AddrU.f_inflate_fast + 0x5ac)) : word).
Proof. exact (wlegB_bk_of_loop _ wtripB_bk_22a2c). Qed.
Lemma wlegB_bk_22a98 : wlegB_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem) ((waddr! (AddrU.f_inflate_fast + 0x618)) : word).
Proof. exact (wlegB_bk_of_loop _ wtripB_bk_22a98). Qed.

(* ---- wleg2: wnext bytes from the window's start ---- *)
Lemma wtrip2_bk : forall SV m ob w i k regs,
  KR regs -> MEMI SV m ob ->
  getr regs 5 = zw (P0 + w) -> getr regs 7 = zw (P0 + w) -> getr regs 13 = zw (P0 + i) -> getr regs 9 = zw (P0 + i) -> getr regs 29 = zw k ->
  1 <= k < 2 ^ 31 -> 0 <= w < ON -> 0 <= i < ON ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom)
              (mkst R (if k =? 1 then ((waddr! (AddrU.f_inflate_fast + 0x4ac)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x480)) : word)) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get ob w))) s6u_rom)
   /\ KR R /\ getr R 5 = zw (P0 + w + 1) /\ getr R 7 = zw (P0 + w + 1) /\ getr R 13 = zw (P0 + i + 1) /\ getr R 9 = zw (P0 + i + 1)
   /\ getr R 29 = zw (k - 1) /\ getr R 1 = zw (P0 + i + 1)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob w i k regs HK HM H5 H7 H13 H9 H29 Hk Hw Hi.
  pose proof (src_read_bk SV m ob w (P0 + w) HM Hw eq_refl) as RD.
  pose proof (MEMI_ob_b SV m ob HM w Hw) as [Hv0 Hv1].
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kr_destr HK. clear_layout.
  destruct (Z.eqb_spec k 1) as [K1|K1].
  - symex s6u_segs fastC6 14%nat [false; false; false] [RVal (EVar 37%nat)]
      [(5, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (13, EAdd (EVar 34%nat) (EVar 35%nat));
       (9, EAdd (EVar 34%nat) (EVar 35%nat)); (29, EVar 36%nat); (18, ELit 2); (8, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 256)] NoRegions
      [P0; w; P0; i; k; arr_get ob w] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    repeat lazymatch goal with
      | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
      | |- forall q, _ => fr_weak Hfr
      end.
  - symex s6u_segs fastC6 14%nat [false; false; true] [RVal (EVar 37%nat)]
      [(5, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (13, EAdd (EVar 34%nat) (EVar 35%nat));
       (9, EAdd (EVar 34%nat) (EVar 35%nat)); (29, EVar 36%nat); (18, ELit 2); (8, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 256)] NoRegions
      [P0; w; P0; i; k; arr_get ob w] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    repeat lazymatch goal with
      | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
      | |- forall q, _ => fr_weak Hfr
      end.
Qed.

Lemma wleg2_bk_loop : forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 5 = zw (P0 + w) -> getr regs 7 = zw (P0 + w) -> getr regs 13 = zw (P0 + i) -> getr regs 9 = zw (P0 + i) -> getr regs 29 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 31 -> 0 <= w -> w + Z.of_nat k <= ON -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x4ac)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk (FWin w) ob i k)
   /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 1 = zw (P0 + (i + Z.of_nat k)) /\ getr R 9 = zw (P0 + (i + Z.of_nat k))
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H5 H7 H13 H9 H29 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (MEMI_ob_b SV m ob HM w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtrip2_bk SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H5 H7 H13 H9 H29 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A5 & A7 & A13 & A9 & A29 & A1 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get ob w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit_bk fidx from_succ]; exact HM1|].
    split; [rewrite A13; f_equal; lia|]. split; [rewrite A1; f_equal; lia|]. split; [rewrite A9; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A5; f_equal; lia) ltac:(rewrite A7; f_equal; lia) ltac:(rewrite A13; f_equal; lia)
                 ltac:(rewrite A9; f_equal; lia) ltac:(rewrite A29; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B13 & B1 & B9 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit_bk fidx from_succ]; exact HM2|].
    split; [rewrite B13; f_equal; lia|]. split; [rewrite B1; f_equal; lia|]. split; [rewrite B9; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wleg2_bk : wleg2_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem).
Proof.
  intros SV m f regs HK HM Hfr H5 H7 H13 H9 H29 Hw1 HwN Hbeg HoN. cbv zeta.
  assert (HwnB : x_wnext X < 2 ^ 31) by (pose proof Hwnext1 as B; change (is_wnext s) with (x_wnext X) in B; exact B).
  destruct (wleg2_bk_loop (Z.to_nat (x_wnext X)) SV m (f_ob f) 0 (f_out f) regs HK HM ltac:(rewrite Z.add_0_r; exact H5) ltac:(rewrite Z.add_0_r; exact H7)
              H13 H9 ltac:(rewrite H29; f_equal; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R & m' & Hms & HK' & HM' & A13 & A1 & A9 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_bk_ob, Hfr; exact HM'|]. rewrite cpn_bk_out.
  split; [rewrite A13; f_equal; lia|]. split; [rewrite A1; f_equal; lia|]. split; [rewrite A9; f_equal; lia| exact Hfr'].
Qed.

(* ---- w3: len bytes, three a trip then a tail, from any source ---- *)
Lemma w3_trip_bk : forall SV m ob fr fout len regs,
  KR regs -> MEMI SV m ob ->
  getr regs 29 = zw (P0 + fidx fr) -> getr regs 5 = zw (P0 + fidx fr) -> getr regs 1 = zw (P0 + fout) -> getr regs 13 = zw (P0 + fout) ->
  getr regs 27 = zw len ->
  3 <= len < 2 ^ 17 -> 0 <= fout -> fout + 3 <= ON -> srcb_ok ON fout fr 3 ->
  let ob' := cblit_bk fr ob fout 3 in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom)
                 (mkst R (if 2 <? len - 3 then ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word)) m' s6u_rom)
   /\ KR R /\ MEMI SV m' ob'
   /\ getr R 29 = zw (P0 + fidx (fr_add fr 3)) /\ getr R 5 = zw (P0 + fidx (fr_add fr 3))
   /\ getr R 1 = zw (P0 + (fout + 3)) /\ getr R 13 = zw (P0 + (fout + 3)) /\ getr R 27 = zw (len - 3)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout len regs HK HM H29 H5 H1 H13 H27 Hlen Hfout Hfout3 Hsrc ob'.
  pose proof HK as HK'. kr_destr HK. clear_layout.
  (* byte 0 *)
  pose proof (srcb_fidx ON fout fr 3 0 Hsrc ltac:(lia) ltac:(lia)) as S0. cbn [fr_add] in S0.
  pose proof (MEMI_ob_b SV m ob HM (fidx fr) S0) as [Fv0 Fv1].
  pose proof (src_read_bk SV m ob (fidx fr) _ HM S0 eq_refl) as RD0.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  symex s6u_segs fastC6 12%nat [false; false; false; false] [RVal (EVar 35%nat)]
    [(29, EVar 32%nat); (5, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (18, ELit 2); (8, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
    [P0 + fidx fr; P0; fout; arr_get ob (fidx fr)] NoVals F0 F0'
    (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
  all: try side. all: guards.
  pose proof (MEMI_cp1 C SV m ob fout _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  clear WP RD0.
  set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob fout _) in HM1.
  symex_reg HR1 (23%bv : reg) as A23. symex_reg HR1 (29%bv : reg) as A29. symex_reg HR1 (6%bv : reg) as A6. symex_reg HR1 (7%bv : reg) as A7.
  symex_reg HR1 (5%bv : reg) as A5. symex_reg HR1 (13%bv : reg) as A13.
  assert (A27 : getr R1 27 = zw len) by (rewrite (Hfr1 27%bv eq_refl); exact H27).
  assert (A18 : getr R1 18 = zw 2) by (rewrite (Hfr1 18%bv eq_refl); exact K18).
  assert (A8 : getr R1 8 = zw (-1)) by (rewrite (Hfr1 8%bv eq_refl); exact K8).
  (* byte 1 *)
  pose proof (srcb_fidx ON fout fr 3 1 Hsrc ltac:(lia) ltac:(lia)) as S1. cbn [fr_add] in S1. rewrite fidx_succ in S1.
  pose proof (MEMI_ob_b SV m1 ob1 HM1 (fidx fr + 1) S1) as [Fv10 Fv11].
  pose proof (src_read_bk SV m1 ob1 (fidx fr + 1) (P0 + fidx fr + 1) HM1 S1 ltac:(lia)) as RD1.
  pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
  symex s6u_segs fastC6 6%nat [false; false] [RVal (EVar 35%nat)]
    [(23, EVar 32%nat); (29, EAdd (EVar 32%nat) (ELit 1)); (6, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 1)); (7, EAdd (EVar 33%nat) (EVar 34%nat)); (8, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
    [P0 + fidx fr; P0; fout; arr_get ob1 (fidx fr + 1)] NoVals F0 F0'
    (mkst R1 ((waddr! (AddrU.f_inflate_fast + 0x69c)) : word) m1 s6u_rom) R2 HR2 Hfr2 Hms2.
  all: try side. all: guards.
  pose proof (MEMI_cp1 C SV m1 ob1 (fout + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
  clear WP RD1.
  replace (P0 + fout + 1) with (P0 + (fout + 1)) in Hms2 by lia.
  set (m2 := wbytes m1 _ _) in Hms2, HM2. set (ob2 := arr_set ob1 (fout + 1) _) in HM2.
  symex_reg HR2 (29%bv : reg) as B29. symex_reg HR2 (6%bv : reg) as B6.
  assert (B7 : getr R2 7 = zw (P0 + fout)) by (rewrite (Hfr2 7%bv eq_refl); exact A7).
  assert (B5 : getr R2 5 = zw (P0 + fidx fr)) by (rewrite (Hfr2 5%bv eq_refl); exact A5).
  assert (B13 : getr R2 13 = zw (P0 + fout)) by (rewrite (Hfr2 13%bv eq_refl); exact A13).
  assert (B23 : getr R2 23 = zw (P0 + fidx fr)) by (rewrite (Hfr2 23%bv eq_refl); exact A23).
  assert (B27 : getr R2 27 = zw len) by (rewrite (Hfr2 27%bv eq_refl); exact A27).
  assert (B18 : getr R2 18 = zw 2) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  (* byte 2 *)
  pose proof (srcb_fidx ON fout fr 3 2 Hsrc ltac:(lia) ltac:(lia)) as S2. cbn [fr_add] in S2. rewrite !fidx_succ in S2.
  pose proof (MEMI_ob_b SV m2 ob2 HM2 (fidx fr + 1 + 1) S2) as [Fv20 Fv21].
  pose proof (src_read_bk SV m2 ob2 (fidx fr + 1 + 1) (P0 + fidx fr + 2) HM2 S2 ltac:(lia)) as RD2.
  pose proof (MEMI_map_P SV m2 ob2 HM2) as WP.
  assert (Eob : ob' = arr_set ob2 (fout + 2) (arr_get ob2 (fidx fr + 1 + 1))).
  { subst ob' ob2 ob1. cbn [cblit_bk]. rewrite !fidx_succ. f_equal. lia. }
  rewrite Eob. clear Eob.
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc].
  - symex s6u_segs fastC6 8%nat [true] [RVal (EVar 35%nat)]
      [(29, EAdd (EVar 32%nat) (ELit 2)); (6, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 2)); (7, EAdd (EVar 33%nat) (EVar 34%nat));
       (5, EVar 32%nat); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (23, EVar 32%nat); (27, EVar 36%nat); (18, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^17)] NoRegions
      [P0 + fidx fr; P0; fout; arr_get ob2 (fidx fr + 1 + 1); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrU.f_inflate_fast + 0x6b4)) : word) m2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: guards.
    pose proof (MEMI_cp1 C SV m2 ob2 (fout + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fout + 2) with (P0 + (fout + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (29%bv : reg) as C29. symex_reg HR3 (5%bv : reg) as C5. symex_reg HR3 (1%bv : reg) as C1.
    symex_reg HR3 (13%bv : reg) as C13. symex_reg HR3 (27%bv : reg) as C27.
    split; [rewrite C29; f_equal; rewrite fidx_add; cbn; lia|]. split; [rewrite C5; f_equal; rewrite fidx_add; cbn; lia|].
    split; [rewrite C1; f_equal; lia|]. split; [rewrite C13; f_equal; lia|].
    split; [rewrite C27; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
  - symex s6u_segs fastC6 10%nat [false] [RVal (EVar 35%nat)]
      [(29, EAdd (EVar 32%nat) (ELit 2)); (6, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 2)); (7, EAdd (EVar 33%nat) (EVar 34%nat));
       (5, EVar 32%nat); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (23, EVar 32%nat); (27, EVar 36%nat); (18, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^17)] NoRegions
      [P0 + fidx fr; P0; fout; arr_get ob2 (fidx fr + 1 + 1); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrU.f_inflate_fast + 0x6b4)) : word) m2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: guards.
    pose proof (MEMI_cp1 C SV m2 ob2 (fout + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fout + 2) with (P0 + (fout + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (29%bv : reg) as C29. symex_reg HR3 (5%bv : reg) as C5. symex_reg HR3 (1%bv : reg) as C1.
    symex_reg HR3 (13%bv : reg) as C13. symex_reg HR3 (27%bv : reg) as C27.
    split; [rewrite C29; f_equal; rewrite fidx_add; cbn; lia|]. split; [rewrite C5; f_equal; rewrite fidx_add; cbn; lia|].
    split; [rewrite C1; f_equal; lia|]. split; [rewrite C13; f_equal; lia|].
    split; [rewrite C27; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
Qed.

Lemma w3_loop_bk : forall k SV m ob fr fout rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 29 = zw (P0 + fidx fr) -> getr regs 5 = zw (P0 + fidx fr) -> getr regs 1 = zw (P0 + fout) -> getr regs 13 = zw (P0 + fout) ->
  getr regs 27 = zw (3 * Z.of_nat k + rem) ->
  (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 0 <= fout -> fout + 3 * Z.of_nat k <= ON ->
  srcb_ok ON fout fr (3 * Z.of_nat k) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk fr ob fout (3 * k))
   /\ getr R 29 = zw (P0 + fidx (fr_add fr (3 * k))) /\ getr R 1 = zw (P0 + (fout + 3 * Z.of_nat k)) /\ getr R 27 = zw rem
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob fr fout rem regs HK HM H29 H5 H1 H13 H27 Hk Hrem Hlen Hfout HfoutN Hsrc; [lia|].
  assert (Hs3 : srcb_ok ON fout fr 3) by (destruct fr; cbn in Hsrc |- *; lia).
  destruct (w3_trip_bk SV m ob fr fout (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H29 H5 H1 H13 H27 ltac:(lia) Hfout ltac:(lia) Hs3)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A29 & A5 & A1 & A13 & A27 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [exact A29|]. split; [rewrite A1; f_equal; lia|]. split; [rewrite A27; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH SV m1 (cblit_bk fr ob fout 3) (fr_add fr 3) (fout + 3) rem R1 HK1 HM1
                 A29 A5 A1 A13 ltac:(rewrite A27; f_equal; lia) ltac:(lia) Hrem ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B29 & B1 & B27 & Hfr2).
    { pose proof (srcb_ok_adv ON fout fr (3 * Z.of_nat (Datatypes.S (Datatypes.S k'))) 3 Hsrc ltac:(lia)) as H.
      replace (3 * Z.of_nat (Datatypes.S (Datatypes.S k')) - Z.of_nat 3) with (3 * Z.of_nat (Datatypes.S k')) in H by lia.
      replace (fout + Z.of_nat 3) with (fout + 3) in H by lia. exact H. }
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_bk_add;
            replace (fout + Z.of_nat 3) with (fout + 3) by lia; exact HM2|].
    assert (EFR : fr_add fr (3 * Datatypes.S (Datatypes.S k')) = fr_add (fr_add fr 3) (3 * Datatypes.S k')).
    { replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia. apply fr_add_add. }
    rewrite EFR. split; [exact B29|]. split; [rewrite B1; f_equal; lia|]. split; [exact B27|].
    fr_chain2 Hfr2 Hfr1.
Qed.

Lemma w3_tail_bk : forall SV m ob fr fout rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 29 = zw (P0 + fidx fr) -> getr regs 1 = zw (P0 + fout) -> getr regs 27 = zw rem ->
  0 <= rem <= 2 -> 0 <= fout -> fout + rem <= ON -> srcb_ok ON fout fr rem ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit_bk fr ob fout (Z.to_nat rem))
   /\ getr R 22 = zw (P0 + (fout + rem))
   /\ (forall q, reg_in q [5; 13; 22]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout rem regs HK HM H29 H1 H27 Hrem Hfout HfoutN Hsrc.
  pose proof HK as HK'. kr_destr HK. clear_layout. pose proof (MEMI_len SV m ob HM) as HL.
  assert (Fa : 0 <= P0 + fidx fr < 2 ^ 63) by (destruct fr; cbn in Hsrc |- *; lia).
  destruct (Z.eq_dec rem 0) as [R0E|RNZ].
  - subst rem.
    symex s6u_segs fastC6 4%nat [true] NoReads [(29, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (27, ELit 0)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32)] NoRegions [P0 + fidx fr; P0; fout] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R, m. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [cbn [Z.to_nat cblit_bk]; exact HM|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
  - pose proof (srcb_fidx ON fout fr rem 0 Hsrc ltac:(lia) ltac:(lia)) as S0. cbn [fr_add] in S0.
    pose proof (MEMI_ob_b SV m ob HM (fidx fr) S0) as [Fv0 Fv1].
    pose proof (src_read_bk SV m ob (fidx fr) _ HM S0 eq_refl) as RD0.
    pose proof (MEMI_map_P SV m ob HM) as WP.
    destruct (Z.eq_dec rem 1) as [R1E|R2E].
    + subst rem.
      symex s6u_segs fastC6 8%nat [false; false; false; true] [RVal (EVar 35%nat)]
        [(29, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (27, ELit 1); (18, ELit 2); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
        [P0 + fidx fr; P0; fout; arr_get ob (fidx fr)] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) R HR Hfr Hms.
      all: try side. all: guards.
      exists R. eexists. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      split; [cbn [Z.to_nat Pos.to_nat cblit_bk]; apply (MEMI_cp1 C); [exact HM | lia | lia]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
    + assert (R2 : rem = 2) by lia. subst rem.
      symex s6u_segs fastC6 8%nat [false; false; false; false] [RVal (EVar 35%nat)]
        [(29, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (27, ELit 2); (18, ELit 2); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
        [P0 + fidx fr; P0; fout; arr_get ob (fidx fr)] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try side. all: guards.
      pose proof (MEMI_cp1 C SV m ob fout _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
      clear WP RD0.
      set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob fout _) in HM1.
      symex_reg HR1 (13%bv : reg) as A13. symex_reg HR1 (22%bv : reg) as A22.
      assert (A1 : getr R1 1 = zw (P0 + fout)) by (rewrite (Hfr1 1%bv eq_refl); exact H1).
      assert (A8 : getr R1 8 = zw (-1)) by (rewrite (Hfr1 8%bv eq_refl); exact K8).
      pose proof (srcb_fidx ON fout fr 2 1 Hsrc ltac:(lia) ltac:(lia)) as S1. cbn [fr_add] in S1. rewrite fidx_succ in S1.
      pose proof (MEMI_ob_b SV m1 ob1 HM1 (fidx fr + 1) S1) as [Fv10 Fv11].
      pose proof (src_read_bk SV m1 ob1 (fidx fr + 1) (P0 + fidx fr + 1) HM1 S1 ltac:(lia)) as RD1.
      pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
      symex s6u_segs fastC6 8%nat [false; false] [RVal (EVar 35%nat)]
        [(13, EAdd (EVar 32%nat) (ELit 1)); (22, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 1)); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
        [P0 + fidx fr; P0; fout; arr_get ob1 (fidx fr + 1)] NoVals F0 F0'
        (mkst R1 ((waddr! (AddrU.f_inflate_fast + 0x6fc)) : word) m1 s6u_rom) R2 HR2 Hfr2 Hms2.
      all: try side. all: guards.
      pose proof (MEMI_cp1 C SV m1 ob1 (fout + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
      replace (P0 + fout + 1) with (P0 + (fout + 1)) in Hms2 by lia.
      assert (HF : forall q, reg_in q [5; 13; 22]%bv = false -> getr R2 q = getr regs q) by fr_chain2 Hfr2 Hfr1.
      exists R2. eexists. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
      split; [subst ob1; change (Z.to_nat 2) with 2%nat; cbn [cblit_bk]; rewrite fidx_succ; exact HM2|].
      split; [symex_reg HR2 (22%bv : reg) as A; rewrite A; f_equal; lia| exact HF].
Qed.

Lemma tail_sim_bk : forall SV m f regs,
  KR regs -> MEMI SV m (f_ob f) ->
  getr regs 29 = zw (P0 + fidx (f_from f)) -> getr regs 1 = zw (P0 + f_out f) -> getr regs 27 = zw (f_len f) ->
  0 <= f_len f <= 2 -> 0 <= f_out f -> f_out f + f_len f <= ON -> srcb_ok ON (f_out f) (f_from f) (f_len f) ->
  let f' := copy_tail_bk X f in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 22 = zw (P0 + f_out f')
   /\ (forall q, reg_in q [5; 13; 22]%bv = false -> getr R q = getr regs q)
   /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
Proof.
  intros SV m f regs HK HM H29 H1 H27 Hlen Hfo Hfon Hsrc f'. subst f'. rewrite copy_tail_bk_cpn by lia.
  destruct (w3_tail_bk SV m (f_ob f) (f_from f) (f_out f) (f_len f) regs HK HM H29 H1 H27 Hlen Hfo Hfon Hsrc)
    as (R & m' & Hms & HK' & HM' & A22 & Hfr).
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  rewrite cpn_bk_ob, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_out, cpn_bk_dist.
  split; [exact HM'|]. split; [rewrite A22; f_equal; lia|]. split; [exact Hfr|]. repeat split; lia.
Qed.

Lemma w3_bk : w3_bk_stmt (LFX:=LFX) (DFX:=DFX) (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (mem:=mem).
Proof.
  intros SV m f regs HK HM H29 H1 H27 Hlen Hbeg Hfon Hsrc. cbv zeta. rewrite copy_while3_bk_cpn by lia.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)) as Hq0.
  destruct (Z.ltb_spec (f_len f) 3) as [Hlt|Hge].
  - rewrite (Z.div_small (f_len f) 3), (Z.mod_small (f_len f) 3) by lia. cbn [Z.mul Z.to_nat cpn_bk]. rewrite fset_len_id.
    destruct (tail_sim_bk SV m f regs HK HM H29 H1 H27 ltac:(lia) ltac:(lia) Hfon Hsrc) as (R2 & m2 & Hms2 & HK2 & HM2 & B22 & Hfr2 & E).
    exists R2, m2. split; [exact Hms2|]. split; [exact HK2|]. split; [exact HM2|]. split; [exact B22|]. split; [fr_weak Hfr2 | exact E].
  - assert (Fa : 0 <= P0 + fidx (f_from f) < 2 ^ 63) by (destruct (f_from f); cbn in Hsrc |- *; lia).
    destruct (w3_pre m (P0 + fidx (f_from f)) (P0 + f_out f) regs HK H29 H1 Fa ltac:(lia)) as (R1 & Hms1 & HK1 & A13 & A5 & Hfr1).
    set (k := Z.to_nat (f_len f / 3)).
    assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
    assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; lia).
    destruct (w3_loop_bk k SV m (f_ob f) (f_from f) (f_out f) (f_len f mod 3) R1 HK1 HM ltac:(via1 Hfr1 H29) A5 ltac:(via1 Hfr1 H1) A13
                ltac:(rewrite (Hfr1 27%bv eq_refl), H27; f_equal; lia) Hk ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (srcb_ok_le _ _ _ _ _ Hsrc); lia))
      as (R3 & m3 & Hms3 & HK3 & HM3 & C29 & C1 & C27 & Hfr3).
    set (f1 := fset_len (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)).
    assert (Ef1 : f_ob f1 = cblit_bk (f_from f) (f_ob f) (f_out f) (3 * k) /\ f_from f1 = fr_add (f_from f) (3 * k)
                  /\ f_out f1 = f_out f + 3 * Z.of_nat k /\ f_len f1 = f_len f mod 3
                  /\ f_in f1 = f_in f /\ f_hold f1 = f_hold f /\ f_bits f1 = f_bits f /\ f_dist f1 = f_dist f).
    { subst f1. destruct (fset_len_fields (cpn_bk X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)) as (-> & -> & -> & -> & -> & -> & -> & ->).
      rewrite cpn_bk_ob, cpn_bk_from, cpn_bk_out, cpn_bk_in, cpn_bk_hold, cpn_bk_bits, cpn_bk_dist.
      replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat by lia. repeat split; lia. }
    destruct Ef1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    destruct (tail_sim_bk SV m3 f1 R3 HK3 ltac:(rewrite E1; exact HM3) ltac:(rewrite E2; exact C29) ltac:(rewrite E3; exact C1) ltac:(rewrite E4; exact C27)
                ltac:(rewrite E4; lia) ltac:(lia) ltac:(rewrite E3, E4; lia)
                ltac:(rewrite E3, E2, E4; replace (f_out f + 3 * Z.of_nat k) with (f_out f + Z.of_nat (3 * k)) by lia;
                      replace (f_len f mod 3) with (f_len f - Z.of_nat (3 * k)) by lia; apply srcb_ok_adv; [exact Hsrc | lia]))
      as (R5 & m5 & Hms5 & HK5 & HM5 & D22 & Hfr5 & E).
    exists R5, m5. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms3 | exact Hms5]. }
    split; [exact HK5|]. split; [exact HM5|]. split; [exact D22|].
    split; [fr_chain3 Hfr5 Hfr3 Hfr1|].
    rewrite E5, E6, E7, E3, E8, E4 in E. destruct E as (? & ? & ? & ? & ?). repeat split; try assumption. lia.
Qed.
End Walk.
End FXG.
