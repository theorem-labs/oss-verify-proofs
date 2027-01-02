(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_2 carried to the dsl plain image by        's pipeline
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import L1SymSplitE1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_2p () := KReplay.lz_vm "#$G7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t_G1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6P6If6_1p7KREGS6pC9!srU3J6S:InffastCtx6ffx_of!tdW8ZlibSpec6zmodel<InflateState:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addrC;!wcZ2DP2Zi4IS6P:is6_LENFIX!sug;is6_DISTFIX!wl{code!wl|code!}<25Logic2eq00C8!tEVPropExec4getrK!#3sC1!#3s=Z!#3N-!tk-4True01C!t'@4BvWf!z@W2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2le!uO@1!s`>tC!t?78eq_ind_r!s`<6modulo!sF<3pow!sC<9mod_small!sI<>pow_pos_nonnegI!wa=!v6=:pow!sf&!{;t7is_bitsK!{7;1!#9g;:comparison!u3>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%!uh$!#;$-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5K!#AkB2!tZE7!x9<8B!v;&C!{&@CZ!sT$Checker_sou!xn?bool!#E+-!sF81!t@A=!t@0C!{^<4find!}x<4la!sD?ones!#5x<land_ones!}J@!#8$<3add!#5Kf;!#5K%Fast6x_last!s}s5x_end!s|vb!#8Fh!s|/7x_wsize!s~whav!s~xnext!zc>xor!#@Hd5zaluwK!#M:?5Instr5aluop03!#@@?3!u~g6ZIface6wrap32!|8=sub!#Em9x00I!#EmU6CatSim6msteps00!#OP[2DP5DPImg5psegs!#GI`mk!}qY!#Q&$D6P6Segs6p7s6p_rom!#LB[!#Qv'2p3FXG5d1_pc!zAZ9!zA%Tac6reg_in!#AeA2!#8gA!y==8eqb_spec!#9q;7reflect!#C[=3eqbC!tP<negb!tn,5Lists7ListDef6Forall02I!vGY6!vG%8sidecond00C!sobc_denot!x#d3mkE!v2<3app!y1eNoVals!snd2F0!udeF0'K!x1j1!#6nF;branch_!sX$2K!#88c4expr06!sok!}G=3nat!sEC1!tUk1!#Tkeed!}sC1!}&a9scs!}'j=!t`%_of_rev!#Q{73and!u$\!t8,7pins_ok!#I$<prod00I!x8j!#Iq=!t7$!#OaF3!x|fvv!vYd8vb_goalsI!{k@!#4Cd8f!t7&!sperg!u%&!{P`6region!uQf;symex!#PC$!#k8gfastC6!#:3d7NoReads!#8[`9sym_state01!w9bsentry!}?\!t_5!#?Ha3run!xme!uK$!t_%!#?K;6length!#r^=N00!#g#@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~Re7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s!#LF\!|\'mem!#>0_!v2+_log!#hz9x!#z&h=!#z&$P_frame!#mm;tra!xPc6sr_ge!#A;d:!#PA$_sub!t}83not!#cfD3!{^e!#;{%!#8Y`!#;z&!#E;a7flat_ok!#NQ<sn!|lcsok!t0@fst!$&M:?!s<2>Riscv!sE+8store!}q]!w[,>!#>w%!sv'!xv5;ZifyClasses;rew_iff_rev!#\;2Peano2le!#o;7!sk/5mkre!#ui<6of_na!#`Y34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!~&9!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!#jQ?3!v~=to!v~$!yPc6NoDir!#C_a!#Bm&1!#a'V7CatExec6wbytes!|ZK6BvBase=Z_to_le_!sc%!#|$r3BAD!#f]m3ar!#i6W!$4m2MEMINV!tgn7arr_len!v_t9ic_outbuf!unf:FINV_map_S!stf3FF1!smf9MEMI_FINVC<!ssU!#h364Walk7eob_mem!#:\]Aux3sep!#irj7brk_mem!#|VC1!zWnOMSG_invalid_literal_!#Lq$_!$7gw4TYPE!x8q!vV$sg!#F6_9InflCtx6p:msg6p!$=O$!#rN\<!#rN$!#F`%!ueo8blk_MODE".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma byte_shl_lt64 : forall v k, 0 <= v < 256 -> 0 <= k <= 55 -> v * 2 ^ k < 2 ^ 64.
Proof.
  intros v k Hv Hk. pose proof (Z.pow_le_mono_r 2 k 55 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)). change (2 ^ 64) with (256 * 2 ^ 56). change (2 ^ 56) with (2 * 2 ^ 55). nia.
Qed.

(* [comment removed for export] *)
Lemma lor_16 : forall b, 0 <= b < 16 -> Z.lor b 16 = b + 16.
Proof.
  intros b Hb.
  assert (Hl : Z.land b 16 = 0).
  { rewrite <- (Z.mod_small b (2 ^ 4)) by lia. rewrite <- Z.land_ones by lia.
    rewrite <- Z.land_assoc. change (Z.land (Z.ones 4) 16) with 0. apply Z.land_0_r. }
  rewrite <- Z.lxor_lor by exact Hl. symmetry. apply Z.add_nocarry_lxor. exact Hl.
Qed.

(* [comment removed for export] *)
Lemma zw_negmask : forall e, 0 <= e < 32 -> zw (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = zw (2 ^ e - 1).
Proof.
  intros e He. apply zw_eqm. rewrite zaluw_sll_m1 by lia. rewrite Z.lxor_m1_r. unfold Z.lnot, Z.pred.
  pose proof (Z.pow_le_mono_r 2 e 31 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)).
  change (2 ^ 31) with 2147483648 in *. change (2 ^ 64) with 18446744073709551616 in *.
  Z.to_euclidean_division_equations; lia.
Qed.

(* [comment removed for export] *)
Lemma code_read_val_lo : forall segs m (A : Z) v,
  cell segs m A 4 v ->
  exists bs, rdn segs m (zw (A + 2)) 1 = Some bs /\ bytes_le_to_Z bs = code_val v mod 256.
Proof.
  intros segs m A v Hc. unfold cell in Hc.
  exists (firstn 1 (skipn 2 (Z_to_le_bytes 4 v))). split.
  - change 2 with (Z.of_nat 2) at 1. rewrite zw_add_nat. exact (rdn_sub segs 2 4 (zw A) m _ 1 Hc ltac:(lia)).
  - rewrite skipn_Z_to_le_bytes, firstn_Z_to_le_bytes by lia. rewrite bytes_le_to_Z_of_Z, code_val_eq.
    change (2 ^ (8 * Z.of_nat 1)) with 256. change (2 ^ (8 * Z.of_nat 2)) with 65536.
    symmetry. apply Z.mod_mod_divide. exists 256. reflexivity.
Qed.
Lemma ctab_read_val_lo : forall segs m A n f i a,
  cells segs m A 4 4 n f -> 0 <= i < n -> a = A + 4 * i + 2 ->
  exists bs, rdn segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = code_val (f i) mod 256.
Proof. intros segs m A n f i a Hc Hi ->. apply code_read_val_lo. exact (Hc i Hi). Qed.
Lemma wrap8_mod256 : forall v, wrap8 (v mod 256) = wrap8 v.
Proof. intros v. unfold wrap8. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

(* [comment removed for export] *)
Definition brk_mem (m0 : word -> option byte) (ZP S md : Z) (mg : option Z) : word -> option byte :=
  match mg with
  | None => wbytes m0 (zw (S + 8)) (Z_to_le_bytes 4 md)
  | Some a => wbytes (wbytes m0 (zw (ZP + 48)) (Z_to_le_bytes 8 (msg6p_addr a))) (zw (S + 8)) (Z_to_le_bytes 4 md)
  end.

(* [comment removed for export] *)
Definition refill2 (inp : arr) (fin hold bits : Z) : Z * Z * Z :=
  if bits <? 15 then (fin + 2, hold + (arr_get inp (fin + 1) * 2 ^ (bits + 8) + arr_get inp fin * 2 ^ bits), bits + 16)
  else (fin, hold, bits).

(* [comment removed for export] *)
Definition dl_pc (op : Z) : word := if op =? 0 then ((waddr! (AddrP.f_inflate_fast + 0x178)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x130)) : word).

(* [comment removed for export] *)
Definition d1_pc (op : Z) : word :=
  if negb (Z.land op 16 =? 0) then ((waddr! (AddrP.f_inflate_fast + 0x194)) : word)
  else if negb (Z.land op 64 =? 0) then ((waddr! (AddrP.f_inflate_fast + 0x498)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x144)) : word).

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
Lemma blk_L0 : forall SV m ob fin hold bits regs,
  KR regs -> MEMI SV m ob ->
  getr regs 13 = zw (I0 + fin) -> getr regs 11 = zw hold -> getr regs 17 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := refill2 (ic_input c) fin hold bits in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom)
    /\ KR R /\ getr R 13 = zw (I0 + fin') /\ getr R 11 = zw hold' /\ getr R 17 = zw bits'
    /\ (forall r, reg_in r [7; 11; 13; 17; 25; 26]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H13 H11 H17 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  pose proof Hinp_b as Hinb. unfold refill2. clear_layout. clear HM.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    symex DPImg.psegs fastC6p 20%nat [false] [RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (11, EVar 34%nat); (17, EVar 35%nat); (6, ELit 14)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (37%nat, 256); (38%nat, 256)] NoRegions
      [I0; fin; hold; bits; x_lmask X; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_L0a" G end.
    assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8)).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A13; f_equal; lia|].
    split; [rewrite A11, Z0, Z1; f_equal; lia|].
    split; [rewrite A17; f_equal; apply lor_16; lia|].
    split; [fr_weak Hfr|].
    pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)). nia.
  - symex DPImg.psegs fastC6p 20%nat [true] NoReads
      [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (11, EVar 34%nat); (17, EVar 35%nat); (6, ELit 14)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)] NoRegions
      [I0; fin; hold; bits] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 13%bv eq_refl); exact H13|]. split; [rewrite (Hfr 11%bv eq_refl); exact H11|].
    split; [rewrite (Hfr 17%bv eq_refl); exact H17|]. split; [fr_weak Hfr|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_D0 : forall SV m ob hold bits regs,
  KR regs -> MEMI SV m ob ->
  getr regs 11 = zw hold -> getr regs 17 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  let idx := Z.land hold (x_lmask X) in
  let here := code_at s (is_lencode s) idx in
  idx < LCN -> code_bits here <= bits ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom) (mkst R (dl_pc (code_op here)) m s6p_rom)
   /\ KR R /\ getr R 7 = zw (LC + 4 * idx) /\ getr R 25 = zw (code_op here)
   /\ getr R 11 = zw (hold / 2 ^ code_bits here) /\ getr R 17 = zw (bits - code_bits here)
   /\ (forall r, reg_in r [7; 11; 17; 25; 26]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here) /\ 0 <= bits - code_bits here < 64.
Proof.
  intros SV m ob hold bits regs HK HM H11 H17 Hbits Hhold idx here Hidx Hcb.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  assert (Hidx0 : 0 <= idx) by (subst idx; rewrite Hlmask_eq; apply land_ones_range; lia).
  (* [comment removed for export] *)
  pose proof (ctab_read_bits DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + idx * 2 ^ 2 + 1) Htab ltac:(lia) ltac:(lia)) as RDbits.
  pose proof (ctab_read_op DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + idx * 2 ^ 2) Htab ltac:(lia) ltac:(lia)) as RDop.
  assert (K22' : getr regs 22 = zw (x_lmask X)).
  { destruct HK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K22 & _). rewrite K22, Hlmask_eq. apply zw_negmask. lia. }
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here) = hold / 2 ^ code_bits here) by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear Htab HM. unfold dl_pc.
  destruct (Z.eqb_spec (code_op here) 0) as [Hz|Hz].
  - symex DPImg.psegs fastC6p 20%nat [true] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (17, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256)] NoRegions
      [LC; hold; bits; x_lmask X; code_bits here; code_op here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_D0a" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7; f_equal; subst idx; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex DPImg.psegs fastC6p 20%nat [false] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (17, EVar 34%nat); (22, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256)] NoRegions
      [LC; hold; bits; x_lmask X; code_bits here; code_op here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x110)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_D0b" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7; f_equal; subst idx; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_LIT : forall SV m ob idx fout regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  getr regs 7 = zw (LC + 4 * idx) -> getr regs 14 = zw (P0 + fout) -> 0 <= fout < ON ->
  let here := code_at s (is_lencode s) idx in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x178)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m' s6p_rom)
   /\ KR R /\ getr R 14 = zw (P0 + (fout + 1))
   /\ (forall r, reg_in r [7; 14; 25]%bv = false -> getr R r = getr regs r)
   /\ MEMI SV m' (arr_set ob fout (wrap8 (code_val here))).
Proof.
  intros SV m ob idx fout regs HK HM Hidx H7 H14 Hfout here.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (ctab_read_val_lo DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (Z.mod_pos_bound (code_val here) 256 ltac:(lia)) as Hvlo.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear Htab.
  symex DPImg.psegs fastC6p 20%nat NoDirs [RVal (EVar 35%nat)]
    [(7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (14, EAdd (EVar 34%nat) (EVar 36%nat))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 256); (36%nat, 2^32)] NoRegions
    [LC; idx; P0; code_val here mod 256; fout] NoVals F0 F0'
    (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x178)) : word) m s6p_rom) R HR Hfr Hms.
  all: try side.
  all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LIT" G end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (14%bv : reg) as A14.
  split; [rewrite A14; f_equal; lia|].
  split; [fr_weak Hfr|].
  rewrite <- wrap8_mod256. apply (MEMI_store_out1 C); [exact HM | lia | apply wrap8_range].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_D1 : forall m op regs,
  KR regs -> getr regs 25 = zw op -> 0 <= op < 256 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x130)) : word) m s6p_rom) (mkst R (d1_pc op) m s6p_rom)
   /\ KR R /\ getr R 25 = zw op
   /\ (forall r, reg_in r [21; 25; 26]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2p ()) [] "#'bkp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q!sM%;O1O1pB1000g002]S1<g003;Q!t?$3gS1=!t6$!t-&>O1S1?Q1:O2S1@g004LS1Ap,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Bg006bS1Cp,1sO1g008>S1D!s4+9[S1Eg00:iS1Fg00<8S1Gp,1Sg00=H!sM%O4S1HQ1EQ1FQ!sC+>d!sC,If0O<S1Jg00@AS1KQ!uw$@[S1Lf1g00A]S1MQ1?g00B@S1NQ!ub&2!s/$!uh&OO1S1P!s2%Qg00B^S1Rg00C:S1SQ1?Q1QO2dO3S1TO2g00C]S1Uf2O1O3g00DbS1Vg00E=S1Wg00EYS1Xf3!sP$F7S1Yf3Q1N!tD'8!t5%ZO1S1[O2!sL%SS1\Q!w\$G1f4g00GQS1]!s\'!tt&^!s6$!x@$_O2S1`O2Q1<Q1KQ1<f0f5O3i201zpB0120g00Gnf4Q1`g00HQS1aQ!sg&=!s%1!t'&bO1S1cO1S1dO1S1eO1S1fO2S1gQ1YQ1XQ1^O2S1hQ1W!s4$fO2!s?']!t$$!sS$iO2!y~%S1j!s/'k!sY'!sg$lg00I9S1mg00IUS1n!sc%f1O3pB0000i212Ha!u;$1S1oQ1lQ1m!si'!t-+pB1!sF$pQ!uO&_O2Q!tl,!v>$q!to'`!td,r!s/%!s|'!tL%_!tL,!tF%!tC1`!tC1Q!vi,!}1$sO2S1t!tK-s!v93!sH$u!tS,v!s/'w!tV1s!tV3S1x!tY1u!uv3y!t\-!~b$zO2S1{!t\-z!t\3!sH$|!t\,}!s/'~!t\1z!t\420!t\1|!t\2!v:0dO1S22O2S23!t\,22!t\2!sH%4!t\+25!s/'6!t\022!t\57!t\0!sk,!t\'8!t\'!#3y%O2S29!v8-!s=+!v>1!sT-:!tf,;!s/'<!vD1!sT&!tl5=!tl1:!tl3>!tl'C!t>,?!tl-C!tl9!sT-@!tl,A!s/'B!tl1C!tl;C!tl1@!tl3D!tl%g00J9S2E!tC,F!x;-E!tq8!sT/G!tq,H!s/'I!xG1E!tq;J!tq1G!tq3Kf1g00KRS2Lg00Klg00LR!tU$^O!y}$heS2MO1S2NQ2Hf4Q!s3%OQ2Af7!s3&PQ2;f:!s3&QQ25f=!s3&RQ1}f@!s3&SQ1vfC!s3&TQ1rfF!s3$Q1j!#7\$M3S2Ug00MSS2VO1g00N?S2WQ!s3'_Q1<f!v0$Xg00O=S2YQ1<!sB$O[S2Zg00P?S2[!s;'PjS2\g00QIS2]Q2]g00QiS2^g00RIS2_Q!sQ&Q2\Q!sG$Q!sB%mS2`!sB:SQS2a!t|%T<S2bQ1<Q1XO2S2cg00T_S2dg00UF!s>$3O2S2eO4g00UiS2fO7S2gQ!t&9Q!s}$Q2eg00VIS2hQ!t'&[O2O4Q!sc%iO7g00W0S2jQ2]O1Q!u:9Q!t4EQ2hg00WR!s4$!t7%^O2Q1;O3!t<&O7O8g00X5!sn,^O2S2kg00XWf0f2Q!yI$YIS2lg00YiS2mO2S2nQ1KQ!s9$ZIf0f2O2Q2mO3dg00[5!vN%f1O3O4S2oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{C$!sr%V!{@%f0O2S2pQ1Yf0!vR$S2qO2!sE,!yL$rQ1Yf1Q1`O2!{m05f0fMfIO2i267__arith!t?$6i277__sat80!s7$7i28!s7%78!s7$8i29!s7&6!s7$9i2:!s7&4!s7$:i2;!s7&2!s7$;i2<!s7&!s{%<i2=!s7%6!s{%=i2>!s7&!s{%>i2?!s7&5!s7$?!s='@!s=&7!s7$@!se'A!s=&9!s7$A!t5'B!tF&1!s7$B!t]'C!s=&3!s7$C!u,'D!s=&!tA%D!s+$9i2E!s=&!tA%E!s+$8i2F!s=&!tA%F!s+$7O3g00[TS2sf4g00\2Q1_O1O2g00\Pf4Q1_Q1gQ1kQ1oQ1pQ1tQ1wQ1xQ1yQ1{Q1~Q20Q21Q23Q26Q27Q28Q29Q2<Q2=Q2>Q2?Q2BQ2CQ2DQ2FQ2IQ2JQ2KQ2NQ2HQ2OQ2AQ2PQ2;Q2QQ25Q2RQ1}Q2SQ1vQ2TQ1jQ2UQ2VO1Q!#3l+]3!{T&!#3b$!|WBcQ2d!|O'_!}`+Q2kQ2o!uy$!xb%!vx%4Q1qf!xb%!xF%!x]%!vP%:!wT%!s+$<!s+$=!s+$>!s+$?!s2-@!sD-A!sV-B!sh-C!sz-!x$&!s+$!wu&O3O6!#Fq$Q2sf4!#FP,eO1!s$$2f4O3f3Q!#KyAQ1B!#;f'!#=]'Q1HQ1If4O!}V%KQ1:Q1Lf5Q1MQ1?Q1^Q1RO3S2tO2Q1U!t-$O1O3!sS9!#I3$>O1S2uO1!s`&v!s`'ZP!s`@P!sX+w!sX&1S!sW@c!sW+x!sW$g00]QS2y!um$g00]nQ1BO1O2O1S2z!so>6O1S2{!sr&|!sr$Q!sm$P0g00_E!sm-}!uq@2uO1!tc+~!so3`[!so,30!so>!#Nn$bO1S31!sw,32!u\'b1!so%1S33!wQAc!se-4!se'cI!se+5!se:22!s[&6!s['da!s[$S37O1S38!tE;_!s^&9!xc'WB!x2@=Q14O1S3:!tu+;!vU%1HO1S3<!uU@3:!uU-=!s^&IO1S3>!v5A=!zc%3?!sf-@!u`'f9S3Ag00fWS3Bg00g_S3Cg00hKS3DQ13O1!#Ej+3Q!s9&!xC%E!u`@!t=0F!t}%3AQ3BQ3C!sn'!#H[+!t%2G!t%A:O1S3H!t++I!z:,1S!ul'!#UZ'!s%5OO1S3J!#3U%!s$1!tL$K!vnAP!uO-L!tI'!{`%WBg00hig00j;Q37!sX$!uK&O2!s4/S3M!t3>>!t-+N!vW&!v;&1S3O!s^>O!s^+P!y6&NQ!|c%S3QO3!yp<!}-/R!s`&^O1S3SO3O2!s$Cg00jXS3TQ1@!s%$Vg00k2S3Ug00l6S3Vg00m>S3Wp,2fxf7!tJ$9!wn4!s++!x$/!s2$3!|+$X!wk'S3Y!s/'Z!x'/S3[!u:&\f9g00n@S3]O5Q!tG'0g00oLS3^f8O1f9Q3]O!~p'J!vq00!v<'Q!sv&_O2S3`Q1Uf8!~>%0Q1?O1S3aQ!#E$%10ZS3bf0g011bS3cQ3a!zq0!#6&-3dQ!sG%3_Q!sP32Q!zW%!sP$Q2UQ3aO1O3S3eO3O3S3fO2g012BS3gO3S3h!u',2f1O2S3iQ1Lf9!s2%jO3!#Dz$i2G1rpB112G!wy%i2H1RpB012HO2f4!sl,7Q!#;B?8Q!#;#?8Q!#:l>8Q2xO2Q!#:;38Q2|O2Q!#9d38Q2~O2Q!#9338Q32O2Q!#8\38Q34O2Q!#8538Q36O2Q!#7m38Q!#7_?8Q3;O2Q!#7<38Q3=O2Q!#6t38Q3@O2Q!#5m38Q3FO2Q!#5&38Q3IO2Q!#3t38Q3LO2Q!#3#38Q!~l$!~_48Q!~L$!~?18Q!~#$!}wI!su09!xQA9!xQ@9!xQ:9!xQ:9!xQ:9!xQ:9!xQ:9!xQ:9!xQA9!xQ:9!xQ:9!xQ:9!xQ:9!xQ:9!xQ:9!xQ:9!xQ79!xQMQ!#7C,Q3UQ3V!#5k';Q3\f=Q!#6#0Q3^f<O1!s>&!t[&!#5z,!#5b$<!#=N$aQ!#45'!#4+$=f1O2!#4%&!#3|-!#3w'0!u<,;!z,A<!z,@<!z,:<!z,:<!z,:<!z,:<!z,:<!z,:<!z,A<!z,:<!z,:<!z,:<!z,:<!z,:<!z,:<!z,:<!z,7<!z,N!ss/=!x0@=!x0:=!x0:=!x0:=!x0:=!x0:=!x0:=!x0A=!x0:=!x0:=!x0:=!x0:=!x0:=!x0:=!x0:=!x07=!x0K!#35=?Q3\fA!#355@O1!s>&!tY&!#353@!#359A!#35N?!yd@@!yd:@!yd:@!yd:@!yd:@!yd:@!yd:@!ydA@!yd:@!yd:@!yd:@!yd:@!yd:@!yd:@!yd:@!yd7@!ydL!sq/A!wh:A!wh:A!wh:A!wh:A!wh:A!wh:A!whAA!wh:A!wh:A!wh:A!wh:A!wh:A!wh:A!wh:A!wh7A!whI!~L>CQ3\fE!~L6DO1!s>&!tW&!~L4D!~L:E!~LOC!yD:D!yD:D!yD:D!yD:D!yD:D!yD:D!yDAD!yD:D!yD:D!yD:D!yD:D!yD:D!yD:D!yD:D!yD7D!yDJ!so/E!wN:E!wN:E!wN:E!wN:E!wN:E!wNAE!wN:E!wN:E!wN:E!wN:E!wN:E!wN:E!wN:E!wN7E!wNG!}j>GQ3\fI!}j6HO1!s>&!tU&!}j4H!}j:I!}jOG!y&:H!y&:H!y&:H!y&:H!y&:H!y&AH!y&:H!y&:H!y&:H!y&:H!y&:H!y&:H!y&:H!y&7H!y&H!sm/I!w4:I!w4:I!w4:I!w4:I!w4AI!w4:I!w4:I!w4:I!w4:I!w4:I!w4:I!w4:I!w47I!w4E!}6>KQ3\fM!}66LO1!s>&!tS&!}64L!}6:M!}6OK!xh:L!xh:L!xh:L!xh:L!xhAL!xh:L!xh:L!xh:L!xh:L!xh:L!xh:L!xh:L!xh7L!xhF!sk/M!vr:M!vr:M!vr:M!vrAM!vr:M!vr:M!vr:M!vr:M!vr:M!vr:M!vr:M!vr7M!vrC!|Z>OQ3\fQ!|Z6PO1!s>&!tQ&!|Z4P!|Z:Q!|ZOO!xN:P!xN:P!xN:P!xNAP!xN:P!xN:P!xN:P!xN:P!xN:P!xN:P!xN:P!xN7P!xND!si/Q!vX:Q!vX:Q!vXAQ!vX:Q!vX:Q!vX:Q!vX:Q!vX:Q!vX:Q!vX:Q!vX7Q!vXA!{~>SQ3\fU!{~6TO1!s>&!tO&!{~4T!{~:U!{~OS!x4:T!x4:T!x4AT!x4:T!x4:T!x4:T!x4:T!x4:T!x4:T!x4:T!x47T!x4B!sg/U!v>:U!v>AU!v>:U!v>:U!v>:U!v>:U!v>:U!v>:U!v>:U!v>7U!v>?!{J>WQ3\fY!{J6XO1!s>&!tM&!{J4X!{J:Y!{JOW!wr:X!wrAX!wr:X!wr:X!wr:X!wr:X!wr:X!wr:X!wr:X!wr7X!wr@!se/Y!u|AY!u|:Y!u|:Y!u|:Y!u|:Y!u|:Y!u|:Y!u|:Y!u|7Y!u|=!zn>[Q3\f]!zn6\O1!s>&!tK&!zn4\!zn:]!znO[!wXA\!wX:\!wX:\!wX:\!wX:\!wX:\!wX:\!wX:\!wX7\!wX>!sc/]!u[:]!u[:]!u[:]!u[:]!u[:]!u[:]!u[:]!u[7]!u[;!z3>_Q3\fa!z36`O1!s>&O!z3:`!z3:a!z3O_!w7:`!w7:`!w7:`!w7:`!w7:`!w7:`!w7:`!w77`!w7<!sa/a!uA:a!uA:a!uA:a!uA:a!uA:a!uA:a!uA7a!uA9!yP>cQ3\fe!yP6dO1!s>&!yP;d!yP:e!yPOc!vu:d!vu:d!vu:d!vu:d!vu:d!vu:d!vu7d!vu:!s_/e!u#:e!u#:e!u#:e!u#:e!u#:e!u#7e!u#7!xt>gQ3\fi!xt6hO1!s>&!xt;h!xt:i!xtOg!v[:h!v[:h!v[:h!v[:h!v[:h!v[7h!v[8!s]/i!te:i!te:i!te:i!te:i!te7i!te5!x@>kQ3\fm!x@6lO1!s>&!x@;l!x@:m!x@Ok!vA:l!vA:l!vA:l!vA:l!vA7l!vA6!s[/m!tK:m!tK:m!tK:m!tK7m!tK3!wd>oQ3\fq!wd6pO1!s>&!wd;p!wd:q!wdOo!v#:p!v#:p!v#:p!v#7p!v#4!sY/q!t1:q!t1:q!t17q!t11!w0>sQ3\fu!w06tO1!s>&!w0;t!w0:u!w0Os!ue:t!ue:t!ue7t!ue2!sW/u!so:u!so7u!so/!vT>wQ3\fy!vT6xO1!s>&!vT;x!vT:y!vTOw!uK:x!uK7x!uK0!sU/y!sU7y!sU,!ux>{Q3\f}!ux6|O1!s>&!ux;|!ux:}!uxO{!u17|!u1,g012bS3kQ2sf~Q2{O2S3lQ1XO2g013DS3m!s]$<Q!s<%3g013gS3n!s6&!|C$nQ2sp+01@!sf$!s=$Q2lQ!sa+!sD%A!sD+!vN>p+01CQ3\p+01!$2/$S3o!vW-2lQ1:g014DS3pf2O1!$Z[3=!$ZU2!$Z<&!$Z90q!$XJ%r!sy%Q3p!u>,D!%-D%XO2S3s!t262!$[d0!tA/=Q!$[_+!tF7t!tF&u!u/:=Q!$\32v!sX&wn010!s#$20000S3x!s701!vQ,!yg:!uQ$!yj9!sb$!ym9S3y!yp-1!xA0B!xA,S3zQ!y\$!x0%1zO2S3{!xz%!yZ,{!xm&n!s1&!yU$s!yC6E!wI+!yCBG!yC&!$,`$S3|!yC3Q!y>&3uQ!va3!s^,!vP>H!vP=!$-F9S3}!vP<F!uN,S3~g014bS40g015CS41g016LS42Q3V!tI$g017SS43!s`$g018XS44!vg$cQ1<!uu%2UQ1<O1!}P$95S45!s0$:=S46g01;AS47O4S48O3S49g01<FS4:Q3gg01=OS4;g01>AS4<g01?JS4=g01@SS4>Q!s%~>g01A2S4?!{H$4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_g01AQS4`Q2{O1O2S4aQ4`Q1XO1O4S4bQ3cQ41Q!vp$Q4;Q4<Q4_!sH$z!sU%c!sU/dQ2UQ41O1O3S4e!$cn%<g01BZS4fQ48Q4aO2Q!s1&!s^&2S4gO3eQ!y,,!sD$bO4eS4hQ40!tO$9Q!t+,!#8N%<!so'cO2Q4gO3S4i!sm4dO4eg01C_S4j!so%O2S4kO6O6g01D@S4l!sV/!ue&bQ4eO3O4S4meQ4mg01EHS4n!sB$!t-'IQ!zw%GQ!zr2H!zr,Q45O3Q46Q!zc%oO3S4p!t3'd!t<,!vU-qO3S4rf0O4Q!ti+IQ4oQ4rO4S4seQ4sg01FWS4t!#;8'!tE%3_O2S4u!~7&I!#cZ$m!}M&RO4!~\,!sK$!v]$3!uq&!u91I!u9,S4v!u<2wQ4_O2!t+&O2S4xeQ4xeg01G2S4yQ4w!t]&cg01H;S4z!xs%H[S4{O2S4|g01IdS4}!x2${Q1QQ4_O4!u|$|!tB%~O3S50eS51Q50Q4t!u1$WQ1Xp+01JO2S52Q1Y!s3$!%1[$53O2Q1mQ4tQ52Q53!%+|~!%+|Dp-0Q1<!%,&2Q2X!%+{+Z!%+{8!%7,:g01JD!sB7f3O6S54O7Q!%7q'gO8!%,N:pB0125i2I4__p!%5T$IS55!t~&1VQ2pf1O2Q2r!#8D,5!s+$IS56f0!w<&`!w<$!s0$p+01\O!t-%6i2J8__sat2!%38%Ji2K!s8'!%2F$Ki2L!s8'!%2o$Li2M!s8'!sn%Mi2N!s8'!%3i$Ni2O!s8&5!t$%Oi2P!s8'!t$%Pi2Q!s8'!%/}$Q!s>'R!s>'!%07$R!sh'S!t4'!%0[$S!t:'T!s>'!v\%T!td'U!s>'!%79$U!u6'V!s>'!tF%V!s+$Ki2W!s>'!tF%W!s+$J!z[~!z[~!z[;54Q2i!z>/i!z>C!z6'7!z6+f1Q!%<U$Yf1!yq%!z=68f0!~c,`!z=7!v}%!wC%!wa%!x#%!s+$N!s+$O!s+$P!s+$Q!s2-R!sD-S!sV-T!sh-U!sz-!xQ&!s+$!xE&O4!#6e+!#4]%g01JhS59!#6g%I!#6g2J!#8z:5:Q4^O2S5;!v4$Q5;!%CG$2!#6r$5<eQ5<eg01KmS5=Q5:Q3cQ4zg01M7S5>Q1<O2S5?Q4}Q!s4$Q4^Q1[O4S5@Q2UQ5?O1S5AO3S5BO2S5CeS5DQ5CQ1RQ1meQ1meS5Eg01MVS5F!u4&J!u43K!u4<GQ5AO2S5HeS5IQ5HQ1Rg01N`S5J!#:r%M!s{&K!s{3L!s{:Q2U!uW%OjS5KQ2lO2O1S5LO4S5MeS5NQ5Mg01Q1S5Op,2fxQ3Vg01R>S5PQ4RQ3cQ2lQ3g!s/,2UQ2lO1O3O3S5Qg01SJS5RQ4~Q5BQ5L!t[%!tf+M!#;Z,5SQ45!tg%Q3[!#LY%3[!v\$S!s2%!%]7$5Tp+01NQ3]g01TSS5UQ4`Q3vO1S5V!wy${Q4=Q4?O1!s4->Q!#Di%5W!s<-@O1S5X!s7-AO1S5Y!s7-BO1S5Z!s7-CO1S5[!s7-DO1S5\!s7-EO1S5]!s7-FO1S5^!s7-GO1S5_!s7-HO1S5`!s7-IO1S5a!s7-JO1S5b!s7-KO1S5c!s7-LO1S5d!s7-MO1S5e!s7-NO1S5f!s7-OO1S5g!s7-PO1S5h!s7-QO1S5i!s7-RO1S5j!s7'!tN/T!w60U!s40V!s4,!um+!uT/Y!sT0Z!s40[!s40\!s40]O1!{&${!z1%!s$3S5k!s=7!s$;S5lQ2Ug01U]S5mO1!yL$^O1S5nQ3cQ5?Q5@!s/&!~b,?!#U;3!s%~!s%dZO1!s$~!s$8S5oO4!vU4!}F%Q!sB8@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%5A!#3TD!s$CS5pQ2UQ5K!#4r%zQ5KQ5K!#<q$q!sA2!s%&{Q1<O2Q5>O2Q4{!sQ%rO9S5sQ4rQ2L!#=d$VdS5tQ2W!#R_$2S5u!u8$!s9+Q!sU$O4S5vO2Q1KQ5ug01WnS5wQ3VQ!#=r$2mQ5QQ5Rg01Y0S5xQ3[!#=]$g01Z=S5yQ1<Q5SO2Q5LO5S5zQ!#Sx&8Q5vO3dQ2ng01Z]S5{Q10f0O1Q10f1O1!#S:&0f2O1f1f0!#h6%<g01[;S5|f3f2O2Q!s/$1O2O3S5!%l0%!#WK%5|!%>&$!s/%0O2!sh&0f3O1f!%jf%1000S5~Q5}!sB&4O1!t$$!sB&g01[ef2!tO%f0n20!#`x&12!s-%0i2X2b!#_~$Xi2Y2b!#OE$Yi2Z1n!s1$ZS60Q!uW45~pB112X!s+$Y!s+$ZS61f0Q19Q3\Q1UQ3[O1S62Q2LQ1<Q3[!wO%!uR$!sK%!uT$Q19Q62O2O3dO4i2[1HpB212[S63f4f3!u4&L!#cv-g01\IS64!#D:%M!#D:2N!#E7:65g01]OS66Q5sO1S67!w`%VQ!%Cj&Q!%Ce%^TS68g01_]Q4~g01`fO2S69Q67!#et$gO3S6:!#d%2Of1O2S6;O3S6<!#d/-!u'%ajS6=!#FG%OQ65Q5sO4!#f;4MQ!#D-$O!#f;$6>!#f;,!#Yv$!u>$boS6?!u>&@O2O1g01d2S6AQ65!se$g01e:S6B!sJ&CO3!#fT%!#o~0!#gp/!vs+N!vs3O!vs<DQ!vf0!v55P!{I&6E!v22Q!v,+PQ6D!v,:N!#iB%P!v,&F!v,5DQ!ux%Q6AQ6D!sv&!uf9!#jV@O!t:&!$]L$S6G!#tL-w!s@,!#j8=!$]i9!sb$!#j896H!#tT0!wP1P!wP3Q!wP<I!wPCR!z_%JO3S6K!wS<RQ6I!wS:P!v?&R!v?&L!wS5I!wS/I!sv&!wS3!uX0Q!uX3R!uX<MQ67f1!uX51L!#6G$S6N!ua&S!s5%OO3S6P!ua<SQ6M!ua:Q!ua&S!ua&Q!ua+1!ua'M!ua/M!sv&!ua1!z-AS!t2&!$[T$S6R!z-4U!z-CT!z-=U!uy%S!z17T!z10!wQ+S!wQ3T!wQ<UQ67f3!wQ86!tG%V!tV&V!~^'W!wN<V!tN&T!tN3U!tN<X!w~:T!vr&V!vr&Y!vr+4!w~'X!w~/X!sS%!w~3!uL57!uL%Z!uL&W!uL'[!uL<W!uL&U!uL3V!uL<\!uL:U!uL&W!uL&]!uL+5!uL'\!uL/!sS&!uL0!zJAW!t0&!$ZT$S6^!zJ4Y!zJCX!zJ=Y!v[%_!zJ7`!zJ0!#4g/jQ6_O3S6a!w&<Z!w&&X!w&3Y!w&<b!w&:X!ux&Z!ux&c!ux+8!w&'b!w&/b!sS%!w&1!tj/[!tj&Y!tj3Z!tj<d!tj:Y!tj&[!tj&e!tj+9!tj'd!tj/d!sS%!tj-!xlA[!t-&!$XR$S6f!xl4]!xlC\!xl=!$Xr9S6g!#450!vW']!vW&[!vW3\!vW<h!vW:\!uO&^!uO&i!uO+<!#t|/\!t93]!t9<j!w//j!t'%!w/0!tR3]!tR&_!tR&k!tR+=Q1U!#`g$6l!sH,O3S6mf0i2\1x!v=$\!sz&!s`3!u4+]!u43^!u4<nQ5V!u4+n!tC%2UQ5mO1O3S6o!u<<^!u<&`!u<&p!tZ+>Q!u4%!s@%!xV'ef0O1Q6mQ60Q!#J8'wQ6l!#J0&v!#J02w!#J0+l!#J0%!#J'$!#7'&!#d`$v!#d`,vO2dO3Q6lO3Q1\Q1:Q6!$-^$!u43`!u4&b!u4&q!u4+@f0!s?,O3i2]1b!w<$]S6rf1Q3wf0O6!sx5_!sx&!$Z`$S6s!sx+?!|A&!$Zz&g01f>S6t!}6>a!ss&c!ss&u!}64c!}6Cb!}6=c!#6|$v!}97w!}9'f@Q4t!z#'!v=-!tN&b!tN/!%}+\@O<S6x!u5,!%K'$_O2S6y!u?&a!u?41LfB!u9%z!uH&b!#3X6S6{O2S6|f0Q4tQ6xQ6{g01fXS6}!t~[!yQ$f@Q!%l:%dQ3eO3S6~Q2!|I$[f8OAg01gjS70!uE+1TQ3aeS71O2S72!}_0`!}_3a!}_:g01hHS73Q5lQ71O2!}i$!v>+f<Q71O1S74!|[$:!vX-2!&&9%:Q!tI$!vo,!$+$,fA!w9%75!yR<1LfC!w9$76Q!yO3!|x&!sa+!s3$KQ1:f0!s;&cO!&=`$12]!to0bO1O2Q75!|`%aQ3hf;f1g01iMS77f1Q6~Q3fQ2nf0O5O2i2^2Hr!sn$^i2_2r!&>V$_O4i2`3A2!#~H$`O4S78O4O4i2a3Hms!s<$a!#3A$i2b4__rc!s4$!~6%ai2c4Hinv!s4$cf1f0O2n211100001012!s/$0!t;%[i2d3Hf!tT%d!sSEe2H!%q'$e!sRC!},&!sL&0!sL-12\000i2f1e!u-$fi2g4Hsok!s4$gi2h3Hfb!s3$hi2i3Hv!s3%ii2j5Hpin!uy%ji2k4Hsc!$$5$ki2l3Hs!v$%l!#>M6!$=}6Q2m!$=~E!$=3-ei2m3H6!#}L$mf0O1g01jYS79Q3~O1!$6Z,!$87,2mQ4;Q!$8#/7:!#_V'3S7;Q!$7=-!sB,f0Q79Q4iO1!$7+27:O4eQ!$6t$Q!$6o97;O3O4S7<eQ7<Q!$6j%!$6&&7:Q4qO3S7=!$5o57=O4S7>eQ7>Q!$36$!#{Q$!#zW$5NQ5MQ!#yI+Q!#yD72mQ!#yD'S7?O3S7@Q!#yB3!#y,1!#xk+Q!#xf%tO1S7AQ5l!#=^&Q5nQ!#eQ,!#eA,5rO9S7BQ7=Q2LQ!#dd3!s@$O4S7C!#dd&Q!#d_1!to%!#d9/7C!#d9$Q!#`@<Q64Q65Q66Q7BO1S7D!#_^7Q68Q69Q7D!#_J+7EQ!#_03Q!#_'07B!#C}'!#^i7Q6?!tD&F!#A,'!#^_$Q6B!s@&GO!#^ZH6DQ!u207EQ!#]kB!tm/!#]Q7!te-!#]Q%!t]:!}h6!#]70up!#]7-!#\D:6I!u:5!#[RA!u:/!#[87!u:-!#[8%!u:4!tL'MQ7D!#Z`,7EQ!#Z=B!tL/!#Y{7!tL-!#Y{%!tL2!vX7R!vX4!#Ya'!#Xk46UQ7D!#X;,7EQ!#Ws?6X!u+0!#W%7!u+-!#W%%!u+3!t:,!#Va>6\!t:0!#Uo7!t:-!#Uo%!t:0!v>7^!v>4!#UU'!#T_47EQ!#TQ?6b!tr0!#S_7!tr-!#S_%!tr1!#S_06d!sx0!#Rm7!sx-!#Rm%!sx-!uj7f!uj4!#RS'!#Q`<6h!tX0!#Pn46j!tX/!#P>%!tX0!s`%!#O|2tO1S7Hp!#O|-7If!#>z$!#Ow=6nQ7A!t=%!#O21!#Np/!t$%!#Np67I!#Np/uQ7H!#Np&t!#Np2u!#Np'7H!#Np=t!#Np,t!#Np$7H!#Np'7HQ!#N#$u!#N#,!#Me0!wS$!%%a'!#M`4!#MF0!sT$!#MF'!#LPF!sX$!#LP'6|f0Q!#E$$!#Dy-!#Dq-!s+$c!#ChGd!sLH!#D\c!#DW$!#DO$!#DH$!#DA$!#D8$!#D0$!#D%Q3g!#D%R!s/$mf0O1n10212]12G01021112f1112Z!tQ$]!s+$_!tW7o!tW7!#EZ$rQ!$`+?!$_9-ei2n3H16!s6$n!{=%9Q3z!#EU+!#DY&D!#NW%B!#NW2C!#Y8:7JO3S7K!#F4,!$Wd-7L!#Ep01!$V2&7J!$W-'7J!$W-+O3!#F8/DQ7JQ7LO4eQ!$V9$7KO2!#F>-!sG$!#Ev%L!#GG-MO4S7NeQ7NQ!$V21E!uY&C!uY3D!uY<OO3Q7M!#Fu0EQ7OQ!t5%PeQ7PQ!$Ua1D!#Pb%Q!#OR%E!s~$!$Ua$B!$Ua1!sK$!#Rt+D!th3E!th<R!$U^17SeQ7SeQ4yQ7R!sr&~O3S7TeQ7T!$Ts2FO2S7U!$P]%F!$Ts$7V!$Ts'7UQ7V!&Zq~!&ZqE55Q!$RQ,\!$RQ'\p+01X!$K:~!$K:L!vA~!vAH7Q!$NU0\!vA~!vAZ!$NU5Q!$NP'E!{V3F!{V<W!$NP$7X!$NP$7X!$NP/7YeQ7YeQ5=Q7WQ5BO2S7ZeQ7ZQ5EQ5FQ48!$M%$7[eQ7[Q1RQ!$Ly'IQ4oQ5LO4S7\eQ7\!#Qd47?!#QC2HQ4v!#QC5J!#QC,qO1S7!$IQ-!$K'+!$Jv'!$Jn'!$Jf'!$J^'!$JV'!$JN'!$JF'!$J>'!$J6'!$J-'!$I~'!$Iv'!$In'!$If'!$I^'!$IV'!$IN'!$IF'!$I>'!$I6+=Q4SO1Q!$GMQ7^!#T:J_Q7M!#T:8_!#6k%`!#T:;!wf$!$9n,Q!$9i$4v!$9i%!#TS-`!#TSG5:Q66Q7_O1S7a!#TS?a!#TS,b!#h>2K!#et4!#I6/KQ5:Q7_!#qf6I!yj&KQ3!$}t0!#8~$5:Q6?!to&c!#G{&5:!sX%6B!s@&d!#T~I5GQ!u]0!u@5L!u@BL!sj$!u@8J!#lA%L!u@:GQ!u8-G!sP%!u0:!#wb@K!t7&!%t>4r!s=,!#mO=L!#mO<!%tCG!vl'!#52$L!#52%5S!#4x1e!w2CN!w2BNQ7e!w2:L!uy&N!w297e!w2-7e!ss&d!#WI95Q7a!#WI-!tw'6NQ6;!tn>!#\}$!tn8M!tn&O!tn1!#Wk'5!tn-!#]4&!tn2!#[EC!x[$!#[E:!we+O!#9q2P!#9q9Q7a!#X@-!u{+VQ6J!u{>!#[w$_!#[w64!#[w,c!#[w3d!#XK7!tE+ZQ6O!tE>!#[p$_!#[p65!#[p,c!#[p3d!#XVAR!w%4!#[n:!{:0jQ!$662Q!#[i4_!#[i68!#[i,c!#[i3d!#Xa:!#[O$_!#[O69!#[O,c!#[O3d!#Xa?^!uu4!#[M:!tX+Y!z$&W!z$3X!z$<_!#[b6<!#[b,c!#[b3d!#Y63!#[J+!#Y6$qO1S7fp!$/['O3S7g!#Y62!s[2!#\#%]!#\#2!$%W'!tB1!~@-Z!~@&\!~@1>Q!tQ%!s=%!#Y_1g!#Y_/rQ7f!#Y_&q!#Y_2r!#Y_+f!#Y_=q!#Y_,q!#Y_%f!#Y_+fQ!$%Q'!#]?,!$%7%^!tq+012]f1Q3r!#Z--!#^[+?!xx&!#^[+!#Z-4k!yN4!#][&Q!#9}:^!#9}<_!#z$$h!#:$<!#Zy/!uQ-!tK&^!tK-!$#d-!$#Z']!tK4!$#Q'^!$#Q77i!{\$!$#N$7iQ!$#I`\f@Q3e!$#;%Wf8OAQ!$#6$!#~}'6jQ73Q7^!#~K2]O1Q!#~D1]!#~D8!uY%!#Tc'!#~:'!w>576Q!w23!#~1/^!#~16_O!#~18^!#~17Q77f1Q3e!#~+-!sc$^!s+$_!{E&`O4!#_l~!#_l~!#_lV!#^;7!#_l$!#^;N!s/$n!#_l^!tT&~!#5'%!&Zj5p+01@O1!sD,!~8>@!~8=!&ZvCei2o3K28!s6$oi2p2K!#`d$p!wK+0!wq9i2q2K!$~4$q!ww7!sR1r3K!$~g%r!$'jDs3K19!s3$s!sSEt3K2!|#%t!tUEu3K2!ur%u!sSEv3K1!v7%v!sSEw2K!u%%w!sREx2K!s~%x!sREy3K3!$a'$y!sSEz3K3!s3%z!sSE{3K2!u%%{!sSE|3K2!s3%|!sSE}3K!#gB%}!sSE~3K1!y]%~!sSD303K1!x-$30!sSE13K1!s3$31!sSE22K!t#%2!sR=i333HK'pB2133i344E255!s4$4i353Hop!sh$5i363H!%/8$36i372HK!s2$7i384regs!s4$8i392!sY&9i3:1m!s1$:o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_L2 : forall SV m ob idx hold bits regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  let here := code_at s (is_lencode s) idx in
  let op := code_op here in
  getr regs 7 = zw (LC + 4 * idx) -> getr regs 25 = zw op -> getr regs 11 = zw hold -> getr regs 17 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> op < 16 ->
  let idx' := code_val here + hold mod 2 ^ op in
  let here' := code_at s (is_lencode s) idx' in
  idx' < LCN -> code_bits here' <= bits ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x144)) : word) m s6p_rom) (mkst R (dl_pc (code_op here')) m s6p_rom)
   /\ KR R /\ getr R 7 = zw (LC + 4 * idx') /\ getr R 25 = zw (code_op here')
   /\ getr R 11 = zw (hold / 2 ^ code_bits here') /\ getr R 17 = zw (bits - code_bits here')
   /\ (forall r, reg_in r [7; 11; 17; 21; 25]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here') /\ 0 <= bits - code_bits here' < 64.
Proof.
  intros SV m ob idx hold bits regs HK HM Hidx here op H7 H25 H11 H17 Hbits Hhold Hop16 idx' here' Hidx' Hcb.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (code_op_range here) as Hop. change (code_op here) with op in Hop.
  pose proof (code_val_range here) as Hval.
  pose proof (Z.mod_pos_bound hold (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  assert (Hidx'0 : 0 <= idx') by (subst idx'; lia).
  pose proof (ctab_read_val DPImg.psegs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (code_op_range here') as Hop'. pose proof (code_bits_range here') as Hcbr'.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here') = hold / 2 ^ code_bits here') by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here')).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) op) (-1)) = hold mod 2 ^ op).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout. clear HM. unfold dl_pc.
  destruct (Z.eqb_spec (code_op here') 0) as [Hz|Hz].
  - l1sx_open DPImg.psegs fastC6p 24%nat [false] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (25, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat); (5, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [LC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x144)) : word) m s6p_rom) R HR Hfr Hms.
    5: l1sx_ob_sok.
    4: l1sx_ob_fb.
    3: l1sx_cut_vb.
    6-18: l1sx_go.
    3-5: l1sx_go.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: try side.
    all: match goal with |- @ex _ (fun _ => msteps _ _ _ /\ _) => idtac | |- ?G => idtac "LEFT_L2a" G end.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - l1sx_open DPImg.psegs fastC6p 24%nat [true] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (7, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (25, EVar 34%nat); (11, EVar 35%nat); (17, EVar 36%nat); (5, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [LC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x144)) : word) m s6p_rom) R HR Hfr Hms.
    5: l1sx_ob_sok.
    4: l1sx_ob_fb.
    3: l1sx_cut_vb.
    6-18: l1sx_go.
    3-5: l1sx_go.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: try side.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op DPImg.psegs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (7%bv : reg) as A7. symex_reg HR (25%bv : reg) as A25. symex_reg HR (11%bv : reg) as A11. symex_reg HR (17%bv : reg) as A17.
    split; [rewrite A7, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A25; f_equal; lia|].
    split; [rewrite A11, ZS; reflexivity|].
    split; [rewrite A17; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_MSG : forall m A regs,
  getr regs 10 = zw ZP -> getr regs 5 = zw A -> 0 <= A < 2 ^ 63 ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> m x <> None) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4c0)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4cc)) : word) (wbytes m (zw (ZP + 48)) (Z_to_le_bytes 8 A)) s6p_rom)
   /\ getr R 5 = zw BAD /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2p ()) [] "#%:fp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ':O1S1;i201xpB1120g002]S1<g003;Q!tD$3gS1=!t;$!t3&>O1S1?Q19O2S1@g00@AS1AQ!t0$@[S1Bf0g00A]S1CQ1?g00B@S1D!sh$>!sh%Eg00B^S1Fg00C:S1GQ1?Q1EO2dO3O2g00C]S1Hp,2ZPO1O3Q!t+$Q1Bf1Q!sz$Q1D!sr$S1IQ1FQ!sf&I!sf$S1JO2Q1Hf2O1O3g00DbS1Kg00E=S1Lg00EYS1Mf!t6%F7S1Nf3g00GQS1OQ!tu&!u_&P!s6$=!s%1!sB&Q!s,%RO1S1SO1S1TO2S1UO2O2!tz$KQ1L!u7$g01[;S1VQ18f0O2S1WO2Q1NQ1Wg00]QS1X!sM$!tI'!s%+!t/$O1S1Y!s,%ZO2O2O2g01jY!v/$;f7f1O1g00W0S1[Q1:O1O3O1pB1000!x='1C_g015CS1\g016LS1]g00l6S1^f6g017SS1_f4g018XS1`Q1<g011bS1aQ1<!th&aQ1<f5g00M3S1bQ1<!t7$3g0195S1c!s0$:=S1dg01;AS1eO4S1f!x9%1D@S1gQ1^f6Q1fQ1bQ1\O1O4S1heQ1hg01EHQ1\Q1]Q1^f7Q1_f5Q!tV$Q!tQ46Q!tL-Q1cO3Q1dQ!t=%iO3!t''f0O4Q!tB%7Q1i!tB/jeQ1jg01FWS1k!ym,6!ym'EQ1FO3O2S1lQ!z?0K!sS6I!sS$S1mO2S1nQ1Hf7O1O3S1og00I9S1pO2f5Q1kQ1oQ1pf4Q1FO4O4!st-lQ1Hg01BZS1qQ1_f6!uq;7!uq>rg01?JS1sg01@SS1tQ!s%~tg01A2S1u!zT%vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO2!x&2nQ1HQ1qQ1rQ1sQ1tQ!sO%GO1S2H!sT'pO2O2S2IeQ2Ieg01G2Q1rf6Q1ag01H;S2J!|2%H[S2KO2S2Lg01IdS2MQ1<Q2KQ1EQ2FO4Q1aQ2LQ!s=,IQ2HO4Q1bQ2L!x6%S2NO3S2OeQ2O!y=$KQ1LQ1M!z6%2S2PQ1N!xt&UO2S2QO2!sK$!sN&f8O2S2RQ1Nf8!sH&SO2S2T!u<$Q1kQ2PQ2Qg00HQS2UQ1PQ1TO2S2VQ1NQ1MQ1!t4$W!st%!sB$!s?'UO2!#3N$S2X!s/'Y!sN'!s\$ZQ1pg00IUS2[!t$%f1O3pB0000i212HapB0121S2\Q!sS$!sd'!t%+pB1!sF$]Q!tj&DQ1!xs$^O2S2_Q!tg+2^!tg,OQ1P!s7$S2`!tr,a!s/'b!t:&!tb%2^!tb,!t\'c!t\0!sk,!t\'d!t\-!zL$eO2S2f!t\-e!t\3!sH$g!t\,h!s/'i!t\1e!t\5j!t\1g!t\3k!t\-RO1S2lO2S2m!t\-l!t\3!sH$n!t\,o!s/'p!t\1l!t\5q!t\1n!t\3r!t\%g008>S2sp,1sO1O2S2t!t_-!s=+!te1!sT-u!tk,v!s/'w!tk1!sT&!tq5x!tq1u!tq3y!tq+6bS2z!tC,{!tq-z!tq9!sT-|!tq,}!s/'~!tq1z!tq:30!tq1|!tq231!tq+J9S32!tC+33!tq,!s=,!tq0!sT/4!tq+35!s/'6!tq0!sT'!tq57!tq0!sq,!tq'8f1g00KRS39g00Klg00LRQ!~Z&O2Q2WeS3:O1S3;Q35f4Q!s3%<Q2}f7!s3&=Q2vf:!s3&>Q2of=!s3&?Q2hf@!s3&@Q2afC!s3&AQ2XQ1<Q1bg00MSS3BO1g00N?S3CQ!s3'_S3DQ1<f!u|$Eg00O=S3FQ1<!sE$O[S3Gg00P?S3H!s;'PjS3Ig00QIS3JQ3Jg00QiS3Kg00RmS3LQ!sQ&Q3IQ!sG$Q!sB$SQS3MQ1<g00T<S3N!ti$MO2S3Og00VIS3Pg00UFS3Q!sA$3O2S3RO4g00UiS3SO7S3TQ1[Q3JO1Q!t59Q!t0$Q!sx$T_S3UQ3RO4Q!sc%VO8g00X5!s_,KO2S3Wg00XWf0f2Q!wg$YIS3Xg00YiS3YO2S3ZQ1AQ!s9$ZIf0f2O2Q3YO3dg00[5!u<%f1O3O4S3[i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!ya$!sr%NQ1Mf0O2S3\!#:7%!wa$]!yj-5f0p,2ZPp,4HZP!sR$^i267__arith!t%$6i277__sat78!s7$7i28!s7&6!s7$8i29!s7&4!s7$9i2:!s7&2!s7$:i2;!s7&0!s7$;i2<!s7%6!s{%<i2=!s7&!s{%=i2>!s7&5!s7$>!s='?!s=&7!s7$?!se'@!s=&9!s7$@!t5'A!tF&1!s7$A!t]'B!s=&3!s7$B!u,'C!s=&!tA%C!s+$8i2D!s=&!tA%D!s+$7Q2VQ2YQ2\Q2]Q2_Q2bQ2cQ2dQ2fQ2iQ2jQ2kQ2mQ2pQ2qQ2rQ2tQ2wQ2xQ2yQ2{Q2~Q30Q31Q33Q36Q37Q38Q!}p$Q!}i$Q!}b$Q!}[$Q!}T$Q!}M$Q!}F-!}4$Q!}<&Q3EQ!}$&Q3G!{<9!{S>g01k2S3_!{^$RQ!|f&ZO2O3S3`Q!|c$WRS3a!sG$!sD%PO2S3bQ11Q1SO1O3S3c!|4+d!|qJRQ3PQ!s^-eO8Q3WQ3[!w,$!yW%!wm%4!{D1Xf0!tn$!#BC$3fQ1Nf1!s3&g!{L<!{k$!{A&!x7%!xT%!xq%!y6%!s+$;!s+$<!s+$=!s+$>!s2-?!sD-@!sV-A!sh-B!sz-!yb&!s+$!yW&O4Q1kQ2TQ1p!s/$RQ2S!yk~!ykFp-0!ynXg00RIS3i!xU9Vg01JD!sB7f3O6S3jO7!yA,V!xlCi2E4__p!#5@$E!u$'!#HJ&0O2f1O2Q!#5=0!s+$Ef0Q1NfN!y8$fNfJO!s~%!xt~!xtG!x`~!x`~Q!x[;jQ3e!x>/!~+D!x62f1Q1Nf0Q!#ZS%!~#1!x6,!x[$N!x6~!x6TO!#VG/!zN&g01JhS3kQ1_f7!#VD:8!#VD<3lQ2EO2S3m!#EI$3m!v7'!t3-Q3kQ3lQ2GO2S3n!sO&n!sO+!#SA$3oeQ3oeg01KmQ3lQ1aQ2Jg01M7S3pQ1<O2S3qQ2MQ!s4$Q2EQ1U!#S5$!s=0G!s=&bQ3qO1S3rO3O3S3sO2S3teQ3tQ1FQ1peQ1peg01MVQ1_f8!up;9!up<Q3rO2S3ueQ3uQ1kg01kUS3vQ1^f;Q1_f9!sy;:!vk>wQ2Mg01OjS3xQ3Xg01l^Q2F!#`s3!#b-&!s$'S3y!sJ$YO1S3zO3S3{g012BS3|O4S3}O4S3~Q1KQ!to'!t8$Q!t3$Q3{Q3YO4S40O4S41!#U['!x%%!#bF&3yO2S42O2S43!sA$!s>'zO2Q2gO2S44!#?W~!#?W{!#H7KQ3UQ!#?c1!v3%5O3S46!#>]&47!#>]F!#Fq&Q1Xf1!sn&8!#Me/5Q3^!s\$!#3=~!#3=ES49!xF~!xF}!#CdJ!x@2zO2S4:O3!x\$!#Dx$bQ18O3S4;!xQ+<!xQHf!|6%f1!|3,!xN1!#Ck~!#CkO!#7N&1XQ1q!~{$FO2S4=!zW&>O2!uA%Q4=!uB,O2S4?eg01meS4@Q3wQ3{O2eQ3Xp-0g01nkS4A!#3j&}O3g01oHS4B!#40&g020MS4C!sI-S4DO4Q!ss%4DO2n010!s#$20101eQ3~eQ1kQ41!#Eh%1KQ43Q44!#9e%LQ3y!x0&E!#R$&20jS4F!#7=%HQ42O1S4GQ1|O4Q3YO3S4HO2!{G~!{G~!{G,!#51D!#AC847Q4<O7O8!{6KN!#TT%!yI/f2!y=$!y:'f2!y9/!{W+!#LZ9!#U/&!#Fh~!#FhL1kQ4EQ4H!x~~!x~H!x{1g00]3S4I!x-&!y,'!#5+>45Q3UQ4:!#4`%!xK;Q4Ef!#X>$!w@~!w@Gg021j!}[%42Q1|Q!#9k~!#9k~!#9kN46!#WL&DQ15O1S4JO2S4KO3S4L!x-$!#9h&!#9eNQ48Q4J!#9f~!#9f`g023:g023eS4MQ1tQ1uO1Q1|!#3F%DQ13O1!u8$S4Ng024?S4O!#IT%4Mg024dS4PQ1Lg025D!sg,!s_&39!vp'3!#i}$|Q4J!s<&!s{%QO<!~>~!~>VQ!~9P!yI,!uW%3UQ4K!~FDN!~F~!~FNO4!$-d'!~G$!$-S'!zw$2Q4PQ1|O1S4RO2S4SO2O2f7f1g025f!s]-VQ18f1O2S4TO2S4UQ1NQ4TQ4SO2S4V!#:=$!s<+!t$&J!$//$S4Wg026MQ4UQ4V!sL31<f!#oS$0Q4JO1S4XO2S4YO2g0276S4ZQ4UO1Q4O!wJ$!#`t$!sY,!s4$!z#$ZQ1Nf1f0O2O1i2F1y!sH$F!t%'TQ4T!zR'TO2Q4SQ4Yg027T!s~'!s%/X!t20!s19!#4_$<!s{%g028:!s7%g028]Q1X!t[&4O2i2G1m!s]$Gi2H1n!s1$H!vA$2!tb'2O2Q4RQ4Xg029A!}3&!uQ&P!wk$!tT83p!sg'Pf0O1O2!sI'!}:$4QO<OBO<O6f0O4Q4W!#80~!#80I!#833g029f!vg$DQ1<f2O2f!}V+O4!#\bZ!#=A?6Q3UQ!#rh%!$8S%2S4[!~1+!sc@[Q3PQ4L!#8v&7!#CxB!#i`CUQ!tIP3`!tI+!#dFDI4__x!y'%I!wE'!#Dv$Xf0!#K2%\!#E5$Nf1!}I$\!}o+!sQ%f1f!s2$Nf2!#Mq$!$:?&!#_l3If0!#3/%HO2p,2ZPfF!#E=~!#E=Li2J3Hx!#76$JO2i2K2Hx!v4$K!|?%O8!#`5&4?!s+$!#L<%Q!#L7->!zk$:Dg00j;Q3z!#HS$1!#LE%O2O2eQ!#N'+Q3{O4!#NZ%Q!#NU'40O3!sK/!#NK'40O3S4]!#NK+]!#NK441e!#b/%g01N`!sk+1aQ2J!sn%O2S4^Q3}Q1aQ4^Q40Q1bQ4^!$45%4_O4S4`eQ4`g01Q1p,2fxQ1^g01R>S4aQ1~g02:dS4bg01SJS4cQ2NQ3sQ4_f:!#_@4;!#_@-S4dQ1c!#_A$!#^~0!$B1'2!s/-2!s814!#_D-O1O1S4e!s95fQ1CQ18Q4f!$D=&8Q4f!$D=$4gf<g00n@S4hg01TSg01AQS4i!t[-=!td0!t07jO1S4k!vq$KQ1s!#@y%!s4+!#A2$!s90v!s40w!s40x!s4+!tU&!tO1!s+,S!tX3O1S4l!sr0z!s40{!s40|!s40}!s4+2F!s=,20!sK/2!u;022!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40A!s40B!s40C!s40DO1Q1bQ2K!{-%!s$_S4m!$>~$U]S4ng02;lQ2FQ3yQ1|!$>T'4nO1O3S4oQ1tQ2G!tZ%!#k02!#hN1!s%~!s%g7!z}5!s$~!s$$S4pO1S4q!#nP7!s=71u!vt&4p!sf%r!sJ6!#LJ%!sB8v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=820!s=9!us922!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=%!#vz$!s$c!t+$xQ3{!s/-bQ3x!#4d$s!$T-$!#?W%xO2O1Q4s!s9&!s%&KQ1<O2Q3pO2Q2KO2O1O9S4tQ!$TO%Q39!#y`$VdS4uQ3C!$Te$2S4vQ2MQ!s9,Q!sZ,O4S4wO2Q1AQ4vg01WnQ1^Q4aQ1~Q3YQ4bQ4cg01Y0Q4f!#@B$g01Z=Q1<Q4dO2Q4_O5!sr+8Q4wO3dQ3Zg01Z]S4xQ10f0O1Q10f1O1Q!$PY%0f2O1f1f0O!$]1$<Q1Vf3!#G6$Vf3f1O2O3S4y!#G1$!sI,!$,G$!s/$0O2!sc&0f3O1!sA$3!$CL%4zQ4y!sB&4O1!t$$!sB&g01[ef2!tJ%f0n20!#D:&12!s-%0i2L2b!#IR$Li2M2b!$-~$M!#Pm$S4{Q!uM44zpB112L!s+$M!s+$HS4|f0Q18!#B8-O3S4}Q1HQ4fO1S4~!#Ps&f!wG%!u[$!sS$}O!#Ur%Q4~O2O3dO4i2N1HpB212Nf4f3!u:&Lg00jXS50Q1@!s%$Kg01\IS51Q1_f;!#}Q:<Q!#}Q;52g01]OQ4tO1S53!wj%KQ10Q1?O1S54!#nN&10ZS55f0g01^Tg01_]Q2Ng01`fO2Q53!$,&$|O3S56!$[B+!x0$S57Q1Bf=!xV%!w_%i2O1r!vX$O!u;%ajS58Q1^f=Q52Q4tO4g00k2S59Q1^g00m>S5:p,2fxf;Q4gf=Q4hO5Q!s:'0!$WQ%!uE$bo!uE&;O2O1g01d2S5<Q52f=g01e:!sD&=O3!sk$!#K;$O2i2P1R!xe$PO2Q!w&-Q!v}%<!v};=!v}>>Q!vs,54Q!v;+!v2%>!v2/!v,+Q!v$%>Q5>!v$$Q!u{$!ub+<Q4}f>!uv:>Q!ul%Q5<Q5>f>Q!u]4!uX%!uV1!t-0=Q4}f?!t-4!{>%j!{>%5?g02=3S5@f?Q4Gg02>6S5AQ1|f>!}a$!t@%!~`'!x{$0Q1mO2Q1Hg02?3S5BO1O3S5CQ!y{'Q55f0Q1a!s7$mQ1bQ54!sJ%D!ys+E!v^0?!v^5!uY,O2f0!x/0>!x/;?!x/>F!x/@@!x/?@Q5F!x/7>Q4}f@!x/:F!x//Ff@!x/5!uG,?!uG;@!uG>GQ53f1!uG51B!#71$Q1BfA!uM?AQ5G!uM7?Q4}fA!uM11!uM'G!uM/GfA!uM3!zN>AQ4}fC!vM35?Q5@fCQ4GQ!z6%B!z62!yo%!yG2C!#4?$H!yJ@!v{%A!v{;B!v{<Q53f3!vx86!vx'D!vx?DQ1_fB!tF;C!xC>I!wW7BQ4}fD!vW14!wW'I!wW/IfD!wW4!u;57!u;'E!u;?EQ1_fC!u;;D!u;>J!u;7CQ4}fE!u;15!u;'J!u;/JfE!u;1!yj>EQ4}fG!yj9G!yj,F!yjGG!yj%K!yjA!vi19!vi$!sZ3!vc,HQ1_fF!vc;G!vc>L!vc7FQ4}fH!ue18!vc'L!vc/LfH!vc2!tb+IQ1_fG!tb;H!tb>M!tb7GQ4}fI!tb19!tb'M!tb/MfI!tb/!xE>IQ4}fK!xE9K!xE,J!xEGK!#9RC!v5%KQ1_fI!v5;J!#33<!v26JQ4}fL!u61<!$q<&_fJ!t4;K!wC>N!vi/NfL!vi1!tM0KQ4}fM!sB$S5O!s=+=Q1HQ4jO1S5PQ5@fM!vh,L!vh-S5Q!#p`'!s~&!sj2!u<%K!u<;L!u<>RQ4k!u<+RfMQ4o!u<;LQ4}fN!vc1>Q!u1%N!u1,M!u1-!xS%ef0O1Q5QQ4{Q!#IE&5?Q5P!#I/&j!#I/15?!#I/'5P!#I/%!#I&$!~H'!#Ak+!#e=&jO2dO3Q5PO3g00FS!z/$P!s+$!u<0NQ4}fP!wR&S!s=+@f0Q5@fP!u>,OO2O3S5T!uA&i2Q1b!wL$Qf1Q5?f0O6!t%2MQ4}fO!v?1?!|4&O!t#,N!v?-g01f>!}+;OQ4}fQ!}+9Q!sv,P!}+GQ!#6K$U!}/;f@Q1k!tN'!v5-!t=$T!t+-!#6i'@!#EM&Q!#EH$!tC01BfB!#:t&P!~O7f0g01gj!sr,JQ54eS5VO2S5W!{;,N!{;;O!{;<g01hHQ4mQ5VO2!{B$1HQ4lO1S5Xf<Q5V!$+D%9Q5XO2O!#EO'WQ5XO3Q!%&o-A!uZ?5HQ!vn3!#:/%Ef;f1g01iMf1Q5DQ5DQ3Zf0O5O2i2R2Hr!w:$Ri2S2r!~8%SO4i2T2A!$e]$TO4O4i2U3Hms!s7$U!{d%i2V4__rc!s4$V!s_$Ui2W4Hinv!s4$W!#}m$n211100001012!s/$0!t5%Ni2X3Hf!tN%X!sSEY2H!#Nx$Y!sRC!y\&!sL&0!sL-!#Uh$i2Z1e!u-$Zi2[4Hsok!s4$[i2\3Hfb!s3$\i2]3Hv!s3%]i2^5Hpin!uy%^i2_4Hsc!#u}$_i2`3Hs!v$%`i2a2WZ!tQ$ai2b2HA!s2$bi2c2H!$Yf$ci2d3H1!t|%di2e4regs!s4$ei2f1!sX%f!s+$Go").
Qed.

Lemma blk_MODE : forall m md regs,
  getr regs 12 = zw S -> getr regs 5 = zw md -> 0 <= md < 2 ^ 31 ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> m x <> None) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4cc)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 md)) s6p_rom)
   /\ (forall r, getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2p ()) [] "#%57p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ':O1S1;i201xpB1120g002]S1<g003;Q!tD$3gS1=!t;$!t3&>O1S1?Q19O2S1@g00@AS1AQ!t0$@[S1Bf0g00A]S1CQ1?g00B@S1D!u$'=!sn&!sr%Eg00B^S1Fg00C:S1GQ1?Q1EO2dO3O2g00C]S1Hp,1SO1O3Q!t5$Q1Bf1Q!t'$Q1DQ!t^%IQ1FQ!se&I!se&Q1Hf2O1O3g00DbS1Jg00E=S1Kg00EYS1Lf!t2%F7S1Mf3g00GQS1NQ!t{&!ue&O!s6$=!s%-!s?&P!s,%QO1S1RO2S1SO2O2!to$JQ1Kp,1Sg01[;S1TQ18f0O2S1UO2Q1MQ1Ug00]QS1Vp,1SQ!v<,!v?%!xS3Q!t:%!s$5S1WO2O2O2g01jY!v=$;f7f1O1g00W0S1XQ1:O1O3O1pB1000!xT'1C_g015CS1Yg016LS1Zg00l6S1[f6g017SS1\f4g018XS1]Q1<g011bS1^Q1<!u&%^Q1<f5g00M3S1_Q1<!t6$3g0195S1`!s0$:=S1ag01;AS1bO4S1c!xE%1D@S1dQ1[f6Q1cQ1_Q1YO1O4S1eeQ1eg01EHQ1YQ1ZQ1[f7Q1\f5Q!tU$Q!tP36Q!tK-Q1`O3Q1aQ!t<%fO3!t&'f0O4Q!tA%7Q1f!tA/geQ1gg01FWS1h!yy,6!yy'EQ1FO3O2S1iQ!zJ/J!sR6I!sR+jQ1Hf7O1O3S1kg00I9S1lO2f5Q1hQ1kQ1lf4Q1FO4O4!sq-iQ1Hg01BZS1mQ1\f6!ul:7!ul>ng01?JS1og01@SS1pQ!s%~pg01A2S1q!zM%rO1S1sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO2!w~2jQ1HQ1mQ1nQ1oQ1pQ!sO%CO1S2D!sT'lO2O2S2EeQ2Eeg01G2Q1nf6Q1^g01H;S2F!|'%H[S2GO2S2Hg01IdS2IQ1<Q2GQ1EQ2BO4Q1^Q2HQ!s=,IQ2DO4Q1_Q2H!x6%S2JO3S2KeQ2K!y<$JQ1KQ1L!z1$2S2LQ1M!xr%NQ!#4E+QO1S2MO1S2NO2S2OO2S2PO2!sd$!sg&f8O2S2QQ1Mf8Q!sr%RO2S2S!uU$Q1hQ2LQ2Pg00HQS2TQ1OQ!ss%UQ1MQ1LQ1!s|$V!st%!sB$!s?&2OO2!#3`$S2W!s/'X!sN&!s\%YQ1lg00IUS2Z!t$%f1O3pB0000i212HapB0121S2[Q!sS$!t4'!t%+pB1!sF$\Q!tj%1DQ1!xx$]O2S2^Q!tg,]!tg+!vA%!sH%_!tr,`!s/'a!t:&!tb&]!tb,!t\'b!t\1_!t\3c!t\'!vi$d!tT,1R!tT,S!tI,e!s/'f!tI01R!tI5g!tI0!sk,!tI'h!v#-!{t$iO2S2j!v#-i!v#3!sH$k!t\,l!s/'m!v#1i!t\5n!v#1k!t\3o!t\%g008>S2pp,1sO1O2S2q!t_-!s=+!te1!sT-r!tk,s!s/'t!tk1!sT&!tq5u!tq1r!tq3v!tq+6bS2w!tC,x!tq-w!tq9!sT-y!tq,z!s/'{!tq1w!tq;|!tq1y!tq3}!tq+J9S2~!tC+30!tq-~!tq9!sT-1!tq+3!s/+3!tq1~!tq:34!tq0!sq,!tq&35f1g00KRS36g00Klg00LRQ!~G&O2Q2VeS37O1S38Q32f4Q!s3%9Q2zf7!s3&:Q2sf:!s3&;Q2lf=!s3&<Q2ef@!s3&=Q2`fC!s3&>Q2WQ1<Q1_g00MSS3?O1g00N?S3@Q!s3'_S3AQ1<f!u|$Bg00O=S3CQ1<!sE$O[S3Dg00P?S3E!s;'PjS3Fg00QIS3GQ3Gg00QiS3Hg00RmS3IQ!sQ&Q3FQ!sG$Q!sB$SQS3JQ1<g00T<S3K!ti$LO2S3Lg00VIS3Mg00UFS3N!sA$3O2S3OO4g00UiS3PO7S3QQ1XQ3GO1Q!t59Q!t0$Q!sx$T_S3RQ3OO4Q!sc%SO8g00X5!s_,HO2S3Tg00XWf0f2Q!wg$YIS3Ug00YiS3VO2S3WQ1AQ!s9$ZIf0f2O2Q3VO3dg00[5!u<%f1O3O4S3Xi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!ya$!sr%MQ1Lf0O2S3Y!#9|%!wa$Z!yj-5f0p,1Sp,3HS!sP$[i267__arith!t#$6i277__sat78!s7$7i28!s7&6!s7$8i29!s7&4!s7$9i2:!s7&2!s7$:i2;!s7&0!s7$;i2<!s7%6!s{%<i2=!s7&!s{%=i2>!s7&5!s7$>!s='?!s=&7!s7$?!se'@!s=&9!s7$@!t5'A!tF&1!s7$A!t]'B!s=&3!s7$B!u,'C!s=&!tA%C!s+$8i2D!s=&!tA%D!s+$7Q2UQ2XQ2[Q2\Q2^Q2aQ2bQ2cQ2dQ2fQ2gQ2hQ2jQ2mQ2nQ2oQ2qQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q30Q33Q34Q35Q!}n$Q!}g$Q!}`$Q!}Y$Q!}R$Q!}K$Q!}D-!}2$Q!}:&Q3BQ!|~&Q3D!{:9!{Q>g01k2S3\!{\$OQ!|d&WO2O3S3]Q!|a$WRS3^!sG$!sD%OO2S3_Q11Q2MO1O3S3`!|2+a!|oJOQ3MQ!s^+O8Q3TQ3X!w&$!yT%!wj%4!{?1Vf0!tk$Q2!tR$bQ1Mf1!#@@2!{D/!{a$c!sq$!yx%!x;%!z=%!yK%:!s+$;!s+$<!s+$=!s+$>!s2-?!sD-@!sV-A!sh-B!sz-!yZ&!s+$!yO&O4Q1hQ2SQ1l!s/$QQ2R!yc~!ycFp-0!yfXg00RIS3d!xM9Sg01J!s^8f3O6S3eO7!y9,S!xgCi2E4__p!#56$E!u$'!#H,&0O2f1O2Q!#530!s+$Ef0Q1MfNQ1SO2fNfJO!s~%!xt~!xtG!x`~!x`~Q!x[;e!~DH!#3B$_Q11Q1QO1O3!#34'f!x{/f!x{C!xs2f1Q1Mf0Q!#[F&Mf1!#I&2!xz-!yG$N!xz~!xzTO!#W-/!{:&g01JhS3gQ1\f7!#W'98!#W'<3hQ2AO2S3!#KO%3iQ2!#DS$!t2-Q3gQ3hQ2CO2S3j!sO&j!vf+!#T$$3keQ3keg01KmQ3hQ1^Q2Fg01M7S3lQ1<O2S3mQ2IQ!s4$Q2AQ2O!#St$!s=0CQ1S!#St$3mO1S3nO3O3S3oO2S3peQ3pQ1FQ1leQ1leg01MVQ1\f8!uo:9!uo<Q3nO2S3qeQ3qQ1hg01kUS3rQ1[f;Q1\f9!sx::!vi>sQ2Ig01OjS3tQ3Ug01l^Q2BQ1DQ15O1S3uQ1EO3S3vg012BS3wO4S3xO4S3yQ1JQ!tM'!so$Q!sj$Q3vQ3VO4S3zO4S3{!#U^'!#Q$%!#bu$3uO2S3|O2S3}!s@$!#c4%EO2Q2kO2S3~!#?m~!#?m{!#HKKQ3RQ!#?y1!v2$40O3S41!#3E&42!#>vF!#G,&Q1Vf1!sn&3!#3+0Q3[!s\$!~o~!~oGS44!xF=!x:/!xR/!xF\e!xF$l!xFf!#CzJ!#E;1EO2S45O3!x\$!#8r'8O3S46!xQ+!#DIG3b!|5%f1!|3,!xN1!#D1~!#D1O!#7%&1VQ1m!~y$BO2S48!zW&9O2!uA%Q48!uB,O2S4:eg01meS4;Q3sQ3vO2eQ3Up-0g01nkS4<!#3h&xO3g01oHS4=!#4-&g020MS4>!sI-S4?O4Q!ss%4?O2n010!s#$20101eQ3yeQ1hQ3{!#F-%1JQ3}Q3~!#9@%KQ!#5T$2S4@!#R<&20jS4A!#6q%HQ3|O1S4BQ1tO4Q3VO3S4CO2!{G~!{G~!{G,!#51D!#Aa842Q47O7O8!{6KM!#Th%!yI/f2!y=$!y:'f2!y9/!{W+!#Lv7!#UB%!#G'~!#G'L1hQ4@Q4C!#:d~!#:dF!xx1g00]3S4D!x'&!y&'!#5%>40Q3RQ45!#4]%!xH;Q4@f!#XQ$!w@~!w@Gg021j!~t&|Q1tQ!#9h~!#9h~!#9hN41!#9h&DQ14O1S4EO2S4FO3S4G!x-$6!#W,M!#9b&Q43Q4!#9c~!#9cag023:g023eS4HQ1pQ1qO1Q1t!#3C%DQ13O1!u8$S4Ig024?S4J!#I+%4Hg024dS4KQ1Kg025D!sg,!s_&36!vp'3!#j6$tQ4E!s<&!s{%LO<!~>~!~>VQ!~9P!yI,!uW%3RQ4F!~FDI!~F~!~FNO4!$/5'!~G$!$-}'Q1VQ3|Q4KQ1tO1S4MO2S4NO2O2f7f1g025f!s]-TQ18f1O2S4OO2S4PQ1MQ4OQ4NO2S4Q!#::$!s<+!t$&E!$/?$S4Rg026MQ4PQ4Q!sL31<f!#od$0Q4EO1S4SO2S4TO2g0276S4UQ4PO1Q4!wP$1!#a2$!sY,!s4$!z#$UQ1Mf1f0O2O1i2F1y!sH$F!t%'OQ4O!zR'OO2Q4NQ4Tg027T!s~'!s%/V!t20!s19V!sS&!s{$g028:!s7%g028]Q1V!t[&4O2i2G1m!s]$Gi2H1n!s1$HQ3|!s%$!tb$3|O2Q4MQ4Sg029A!}3&!uQ&K!wk$!tT83l!uK'Kf0O1O2!sI'!}:$4LO<OBO<O6f0O4Q4R!#P:~!#P:I!#833g029f!uz$AQ1<f2O2f!}V+O4!#\}Z!#=A?1Q3RQ!#ry%!$8t%2S4V!~1+!sc@VQ3MQ4G!#8v&7!#CuB!#^UCRQ!tIP3]!tI+!#daDI4__x!y'%I!wE'!#Ds$Vf0!#K/%W!#E2$Mf1Q1VQ4W!}o+!sQ%f1f!#_:%2!#Mn%!$:O%!#_C3If0!#3/%HO2p,1SfF!#E<~!#E<Li2J3Hx!#75$JO2i2K2Hx!v3$K!|>%O8!#_c&4:!s+$!#L8%Q!#L3,49!zj$:Dg00j;Q1E!#HO$1!#LA%O2O2eQ!#N#+Q3vO4!#NV%Q!#NQ+zO3!sK/!#NG+zO3S4X!#NG+X!#NG5{e!#a]%g01N`!sk+1^Q2F!sn%O2S4YQ3xQ1^Q4YQ3zQ1_Q4Y!$4K%4ZO4S4[eQ4[g01Q1p,2fxQ1[g01R>S4\Q1zg02:dS4]g01SJS4^Q2JQ3oQ4Zf:!#^p3;!#^p-S4_Q1`!#^q$Q!$DZ/!$AM-=!s8-=!s;-4!$AS94`!s3/aQ1CQ18Q4a!$DY&8Q4aO2dO3S4bf<g00n@S4cg01TSg01AQ!$Bv2!sv1dO1S4e!v^$GQ1o!#@e%!s4+!#@v$!s90r!s40s!s40t!s4+2D!s=-v!sK0w!s40x!s40y!s40z!s40{!t',B!s=-}!sK0~!s4/20!s40!u>022!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@O1Q1_Q2G!z?%!s$_!$>I$U]S4fg02;lQ2BQ3uQ1t!$=w'4fO1O3S4gQ1pQ2C!tW%!#il1!z&0!s%~!s%j7O1!s$SS4h!sKE!s$AS4iO1!#m48DQ!t,$!sB41q!vy&!sa$1S4j!sJ6!#K[%!sB8r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=820!s=9!vw922!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=%!#uc$!s$c!t+$tQ3v!s/-_Q3t!#4i$k!$SQ$!#>i%tO2O1Q4k!s9&!s%&GQ1<O2Q3lO2Q2GO2O1O9S4lQ!$Sr%Q36!#xI$VdS4mQ3@!$T0$2S4nQ2IQ!s9,Q!sZ,O4S4oO2Q1AQ4ng01WnQ1[Q4\Q1zQ3VQ4]Q4^g01Y0Q4a!#?T$g01Z=Q1<Q4_O2Q4ZO5!sr+8Q4oO3dQ3Wg01Z]S4pQ10f0O1Q10f1O1Q!$P%%0f2O1f1f0O!$\`$<Q1Tf3!#FG$Tf3f1O2O3S4q!#FB$!sI,!$+s$!s/$0O2!sc&0f3O1!sA$3!$Bn%4rQ4q!sB&4O1!t$$!sB&g01[ef2!tJ%f0n20!#CL&12!s-%0i2L2b!#Hc$Li2M2b!$-R$M!#O~$S4sQ!uM44rpB112L!s+$M!s+$HS4tf0Q18!#AK-O3S4uQ1HQ4aO1S4v!#P+&a!wG%!u[$!sS$u!u]$!s1$vO2O3dO4i2N1HpB212Nf4f3!u:&Lg00jXS4wQ1@!s%$Jg01\IS4xQ1\f;!#|;9<Q!#|;;4yg01]OQ4lO1S4z!wi%JQ10Q1?O1S4{!#m[&10Zf0g01^Tg01_]Q2Jg01`fO2Q4zO2O2Q3wO3S4|!$Zb+!x+$S4}Q1Bf=!xR%!w[%i2O1!v`%O!u7%ajS4~Q1[f=Q4yQ4lO4g00k2S50Q1[g00m>S5!#GE$f;Q4bf=Q4cO5Q!s:'0!$Vu%!uB$bo!uB%52O2O1g01d2S53Q4yf=g01e:!sD&4O3!sk$!#JI$O2i2P1R!xa$PO2Q!v~-Q!vy%<!vy:=!vy=55Q!vo,4{Q!v:+!v1%>!v1/!v++Q!v#%>Q55!v#$Q!uz$!ua+<Q4uf>!uu955Q!uk%Q53Q55f>Q!u\4!uW%!uU0!t-1=Q4uf?!t-4!{9%d!{9%56g02=3S57f?Q4Bg02>6S58Q1tf>!}\$!t@%Q!yR%!$h,%f0O2S5!s2$>!~'%!ui%!tb'O2f0!w70>!w7:?!w7>:!w7@@!w7?@Q5:!w77>Q4uf@!w7::!w7/:f@!w75!uF,?!uF:@!uF>;Q4zf1!uF51B!#63$Q1BfA!uL?AQ5;!uL7?Q4ufA!uL11!uL';!uL/;fA!uL3!yU>AQ4ufC!vL356Q57fCQ4BQ!y=%B!y=8!y4%B!y4<!vf%A!vf:B!vf<Q4zf3!vc86!vc'D!vc?DQ1\fB!tE:C!x,><!wA7BQ4ufD!vA14!wA'<!wA/<fD!wA4!u:57!u:'E!u:?EQ1\fC!u::D!u:>=!u:7CQ4ufE!u:15!u:'=!u:/=fE!u:1!yS>EQ4ufG!yS9G!yS,F!yS>F!yS=!vT19!vT'G!vT?HQ1\fF!vT:G!vT>>!vT7FQ4ufH!uV18!vT'>!vT/>fH!vT2!ta+IQ1\fG!ta:H!ta>?!ta7GQ4ufI!ta19!ta'?!ta/?fI!ta/!x5>IQ4ufK!x59K!x5,J!x5>J!x5=!u{$KQ1\fI!u{:J!~g>!ux5JQ4ufL!t|1<!$o,&\fJ!t3:K!w0>@!vV/@fL!vV0!tL1KQ4ufM!sB$S5A!s=+=Q1HQ4dO1S5BQ57fM!vU,L!vU-S5C!#n9'!s~&!sj2!u;%K!u;:L!u;>DQ4e!u;+DfMQ4g!u;;LQ4ufN!va1>Q!u0%N!u0,M!u0-!|}%ef0O1Q5CQ4sQ!#Gd&56Q5B!#GN&d!#GN156!#GN'5BO!#GN$!#GI$!~8'!#@7+!#bo&dO2dO3Q5BO3g00FS!y|$B!s+$!u<0NQ4ufP!wQ&E!s=+@f0Q57fP!u>,OO2O3S5F!uA&i2Q1b!wK$Qf1Q56f0O6!t%2MQ4ufO!v?1?!{x&O!t#,N!v?-g01f>!|p;OQ4ufQ!|p9Q!sv,P!|p>P!|p7f@Q1h!t:'!uy-!t%$F!sp41BfAf0!#6E$O!sv/f0Q4{f9f0Q36Q3UQ3w!#H0$R2r!zm%RO4O4i2S3Hms!x-$S!x4%i2T4__r!$',$T!sQ$Si2U4Hinv!s4$U!#Dw$n211100001012!#O6%!sF$Ni2V3Hfr!s3$V!sSEW2H!#Ik$W!sRC!v@&!sL&0!sL-!#PW$i2X1e!u-$Xi2Y4Hsok!s4$Yi2Z3Hfb!s3$Zi2[3Hv!s3%[i2\5Hpin!uy%\i2]4Hsc!#o~$]i2^3Hs!v$%^i2_2WS!tQ$_i2`3Hmd!s3$`i2a2H!$SE$ai2b3H1!x9%bi2c4regs!s4$ci2d2!sY&!s+%Go").
Qed.

(* [comment removed for export] *)
Lemma brk_msg : forall SV m ob a regs,
  getr regs 10 = zw ZP -> getr regs 12 = zw S -> MEMI SV m ob -> getr regs 5 = zw (msg6p_addr a) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4c0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (brk_mem m ZP S BAD (Some a)) s6p_rom)
   /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob a regs K10 K12 HM H5.
  pose proof (FINV_map_Z _ m (MEMI_FINV SV m ob HM)) as WZ. pose proof (FINV_map_S _ m (MEMI_FINV SV m ob HM)) as WS.
  assert (HA : 0 <= msg6p_addr a < 2 ^ 63).
  { (*      (      ): closed address bounds; the context is not needed *) clear - a.
    unfold msg6p_addr. repeat (destruct (_ =? _); [lia|]). lia. }
  destruct (blk_MSG m (msg6p_addr a) regs K10 H5 HA WZ) as (R1 & Hms1 & A5 & Hfr1).
  destruct (blk_MODE (wbytes m (zw (ZP + 48)) (Z_to_le_bytes 8 (msg6p_addr a))) BAD R1
              ltac:(rewrite (Hfr1 12%bv eq_refl); exact K12) A5 ltac:(unfold BAD; lia)
              ltac:(intros x Hx; apply wbytes_grows; exact (WS x Hx))) as (R2 & Hms2 & Hfr2).
  exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  intros r0 Hr0. rewrite (Hfr2 r0). exact (Hfr1 r0 Hr0).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition eob_mem (m : word -> option byte) (ZP S op : Z) : word -> option byte :=
  if Z.land op 32 =? 0 then brk_mem m ZP S BAD (Some MSG_invalid_literal_length_code) else brk_mem m ZP S TYPE None.

Lemma blk_EOB : forall SV m ob op regs,
  KR regs -> MEMI SV m ob -> getr regs 25 = zw op -> 0 <= op < 256 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x498)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) (eob_mem m ZP S op) s6p_rom)
   /\ (forall r, reg_in r [5]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2p ()) [] "#%npp%1p%2p%3p%4p%5p%6p'2g00N?S10g01H;S11Q11g002]S12g01M7S13O2Q12O2O1g0000S14g000SS15g0011S16Q!s%1g001VS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g002;Q14Q15Q19!sY%?O1S1@pB1!t=$Ag02@HQ12g003;Q!tE$3gS1B!t<$!t4&CO1S1DQ1>O2S1Eg004LS1Fp,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Xp,1sp,1cp,1rO3S1Gg006bS1Hp,1s!uh$8>S1I!s4+9[S1Jg00:iS1Kg00<8S1Lp,1Sg00=!s[&O4S1MQ1JQ1KQ!sC+>d!sC,Nf0O<g02AWg00l6S1Op,3mem!t}$g02Ba!ud$2D4p,1cO1O2S1P!u=/P0f5f4f3O:g00@AS1QQ!vh$@[S1Rf2g00A]S1SQ1Dg00B@S1TQ!vM&6!s/$!vS&UO1S1V!s2%Wg00B^S1Xg00C:S1YQ1DQ1WO2dO3O2g00C]S1Zf3O1O3g00DbS1[g00E=S1\g00EYS1]f4!sP$F7S1^f4Q1T!tA'<!t2%_O1S1`O2O2g02E!uk/!wI%!uW/g02F]!x-'P0Q1PO3f7g02GdQ1!saAf8f7f6f2O;O9Q1>Q1[Q1\!wM%1[;S1aQ1=f0O2S1bO2Q1^Q1bg00]QS!xu$S!u--6!vU-6!s;1!vd,dO1S1eO1S1f!s7%gO1!s$/S1hO2!uk%1jYS1iQ1QQ1@f9f1!yi$W0S1jQ1?O1O3O1!{\%i201xpB1120f4Q!{/BQ1GQ!zo'Q!zj'Q1MQ1Nf5O<!uv$Q!v#$Rf6Q!y,$!uZ'!u9&kQ1XO3S1lO2Q1Z!t;$O1O3!s`?!}#$mO1!s`&n!s`'ZP!s`@V!sX+o!sX&1S!sW@BQ!w#%p!s_+q!s_$Q!xd$I0g00]nQ1GO1O2O1S1r!sr>:!sj+s!sj-P0g00_E!sj-t!uqAmO1!so+u!so3`[!so-v!uOAe!so-w!so$g00b1!sg%1S1x!tVAp!se-y!se'cI!se+z!tLApO1S1{O1S1|!sk&}!sk'da!sk$S1~O1S20!sn>9O1S2!tS&22!xs'WB!xBC8O1S23!u5'24!ve&MO1S25!um@23!um,26!s^&NO1S27!vMAB!zs%28!sf-9!uh'f9S2:g00fWS2;g00g_S2<g00hKS2=!|6$!|q+O3Q!s9&!xS$2>!u`@!t=0?!t}%2:Q2;Q2<!sn'!}k+!t%3@!t%A3O1S2A!t++B!zJ,!#4t5!s%5U!#4V0!s$+!tI$C!vkAV!uL-D!tF'!{m%WBg00hig00j;Q1~!sX$!uH&O2!s4/S2E!t3>!wr$F!t1&G!vW&!v;&1S2H!sa>U!ti+I!ti&T!|{&S2JO3!s[9f!s[+K!s[&kO1S2LO3!#7d$!s$?g00jXS2MQ1E!s%$[g00k2S2NQ1Og00m>S2Op,2fxf8!t@$=!wd1!#9]-B!s216Q2A!wc/S2PO1S2Q!wy1S2R!u2&Sf;g00n@S2TO5Q!tD'0!tD7!t5-2P!sn'!y&-S2V!s{&Wg02I1S2Xf;!#9z'f9O4Q2TO!}c$4Q1DO1S2YQ1Qg00YIS2Zg010ZS2[f0g011bS2\Q2YQ2Gg00M3S2]Q2YO1S2^O3S2_O2g012BS2`O3S2a!wh,2f1O2S2bQ1Rf:f1O2O3!#;h&11rpB1121O2i221RpB0122O2f5!se,8Q!#:r?9Q!#:W?9Q!#:D>9Q!#:%$r!s>5sO2Q!#9<39Q!#8|$v!s>5wO2Q!#8<39Q!#7|$z!s>5}O2Q!#7=39Q!#7#?9Q24O2Q!#6\39Q26O2Q!#6<39Q29O2Q!#5539Q2?O2Q!#4J39Q2BO2Q!#3?39Q2DO2Q!~J49Q!~4$!~#49Q!}l$!}_19Q!}L$!}DI!su0:!xQA:!xQ@:!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQA:!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQ::!xQ7:!xQMQ!#6h,Q2NQ1O!#5@'<Q2Sf?Q!#5T12WQ2Xf?!#4k+=!#4k+2YQ!#3w'!#3n$>!#3n-!#3i&!#3d'0!u%,<!yrA=!yr@=!yr:=!yr:=!yr:=!yr:=!yr:=!yr:=!yrA=!yr:=!yr:=!yr:=!yr:=!yr:=!yr:=!yr:=!yr7=!yrN!ss/>!x0@>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x0A>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x0:>!x07>!x0K!~z>@Q2SfC!~z9C!~z,A!~z?B!~zK@!yQ@A!yQ:A!yQ:A!yQ:A!yQ:A!yQ:A!yQ:A!yQAA!yQ:A!yQ:A!yQ:A!yQ:A!yQ:A!yQ:A!yQ$S2c!yT5A!yT7A!yTKp,5Hd_ZSg02JF!y%$Q1TQ1gO1!#Mj$hO4g012bg00[TS2df!#JZ$;O1S2eO2S2fQ1]O2g013DS2g!tP$2Q!s<%3g013gS2h!s6&!zk$hQ2dfEQ2eO2!s:$Q2ZQ!s^,dfF!sA+3!{@>HQ2SfK!{@7ZQ1Af2g02KHS2ifK!{M+g02?3S2jg02LX!#bM$M:S2kO2S2lO5Q!sS3NeS2mQ1jQ12O1O5n010!s#$20000!|>=J!|>@1!u_,G!u_,S2ng014bS2og015CS2pg016LS2qQ1OfJg017SS2rfGg018XS2s!sj$\Q12fHQ2]!tq%3g0195S2t!s0$:=S2ug01;AS2vO4S2wO3S2xg01<FS2yQ2`g01=OS2zg01>Ag01?JS2{g01@SS2|Q!s%~|g01A2S2}!#N3$~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3Ng01AQS3OQ2eO1O2S3PQ3OQ1]O1O4S3QQ2]Q2pO1!#5^%2g01BZS3RQ2wQ3PO2Q!s1&!sY&2O3S3SeQ!xE&!sA$QO4eg01C_Q2pQ2xO2S3TO6g01D@S3U!sN+2\Q2pQ!t@,O3S3VO4S3WeQ3Wg01EHS3X!sj$!t'$KQ2rfHQ!y@/I!y@,Q2tO3Q2uQ!y1$3YO3S3ZQ3Vf0O4Q!tD%KQ3YQ!t1%[eQ3[g01FWS3\!#3j+I!#VJ&WQ1XO3O2S3]Q1ZfJ!zJ%0I9S3^fFQ1XO4!#4`+!sJ$!v6$rfI!tn0J!tn<_Q3NO!s?%3^O2S3`eQ3`eg01G2Q3_fI!sh$1!wG%H[S3aO2S3bg01IdS3cQ12Q3aQ1WQ3NO4Q2]Q3b!v`%dO3S3eeS3fQ3eQ3\!tu$\Q1]fKO2S3gQ1^fKQ1`O2S3hO2Q3^Q3\Q3gQ3hg00HQS3iQ1k!#]4%1{O1S3jO1S3kO2S3lQ1^Q1]Q1!s4$m!t#%Q3kO!#kI$]g00GQS3nQ1k!s<$S3oO2!#rb%3p!s/'q!s^&!sl%rQ3^g00IUS3s!s^%f1O3pB0000i232HapB0123S3tQ!sS$!tD'!t%+pB1!sF$uQ!u2%2eO2S3vQ!to+!#4D$!u0$!tj%!sH%w!tj,x!s/'y!t2&!tZ%2e!tZ,!tT'z!tT1w!tT3{Q!v`,!}}$|O2S3}!t\,3|!t\2!sH%~!t\+40!s/'1!t\03|!t\442!t\1~!t\243!t\'|O2S44!tT,1!tT3!sH%5!tT,6!s/'7!tT01!tT68!tT0!sk,!tT'9!tT'!#dR&2S4:!tZ-!s=+!t`1!sT-;!tf,<!s/'=!tf1!sT&!tl5>!tl1;!tl3?!tl'H!t>,@!tl-H!tl9!sT-A!tl,B!s/'C!tl1H!tl;D!tl1A!tl3E!tl%g00J9S4F!tC,G!tq,!s=,!tq0!sT/H!tq,I!s/'J!tq0!sT'!tq5K!tq1H!tq3Lf1g00KRS4Mg00Klg00LRQ!~@&O2Q3meS4NO1S4OQ4If4Q!s3%PQ4Bf7!s3&QQ4<f:!s3&RQ46f=!s3&SQ40f@!s3&TQ3xfC!s3&UQ3pp-0Q12Q2]g00MSS4VO1Q10Q4VO1g00N_Q1!#b]$4Wg00O=S4XQ1!$%=$O[S4Yg00P?S4Z!s;'PjS4[g00QIS4\Q4\g00QiS4]g00RIS4^Q!sQ&Q4[Q!sG$Q!sB%mS4_!sB:SQS4`!$%1$T<S4aQ1!#DU$S4bg00T_S4cg00UF!s>$7O2S4dO4g00UiS4eO7S4fg01JD!t+7f3O6S4gO7Q1jQ4\O1Q4fO8g00X5!sU,!t9$hg00XWf0f2Q4MQ2Zg00YiS4iO2S4jQ1Q!s9%ZIf0f2O2Q4iO3dg00[5!t|%f1O3O4S4ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y`$7i284__p!s4%8!x$&!#:>'0O!wp$!s4&1!y{07!s+$8f0Q1^faQ1`O2faf\O3i297__arith!t@$9i2:7__sat78!s7$:i2;!s7&6!s7$;i2<!s7&4!s7$<i2=!s7&2!s7$=i2>!s7&0!s7$>i2?!s7%6!s{%?i2@!s7&!s{%@i2A!s7&5!s7$A!s='B!s=&7!s7$B!se'C!s=&9!s7$C!t5'D!tF&1!s7$D!t]'E!s=&3!s7$E!u,'F!s=&!tA%F!s+$;i2G!s=&!tA%G!s+$:Q3lQ3qQ3tQ3uQ3vQ3yQ3zQ3{Q3}Q41Q42Q43Q44Q47Q48Q49Q4:Q4=Q4>Q4?Q4@Q4CQ4DQ4EQ4GQ4JQ4KQ4LQ!~-$Q!~#$Q!}x$Q!}q$Q!}j$Q!}c$Q!}\1Q!}W/Q4WQ!}F&Q4Y!{G7Q!}$9Q4gQ!|~9Q!|y$Q4dg00VIS4lQ!}#&`O2O4Q!|_%m!|?/mO8Q4hQ4k!vF$!y%%!vo%6!zt%!zl2f1Q1^f0!sx%2Q1^f1!s2$!zl9!{2$a!zl'!s}$!xa%:!wt%!x9%!xV%!s+$>!s+$?!s+$@!s+$A!s2-B!sD-C!sV-D!sh-E!sz-!y&&!s+$!xw&O4!#F=+!}1&g01JhQ2rfJ!#F</K!#F<:4nQ3MO2S4o!#9g$4o!v+'3^O2S4peQ4peg01KmQ4n!#FH&3Q12O2S4qQ3c!s4%Q3MQ1`O4S4r!y1$qO1S4sO3S4tO2S4ueS4vQ4uQ1XQ3^eQ3^eg01MVQ2rfK!tx0L!tx:Q4sO2S4weS4xQ4wQ1Xg01N`Q1OfOQ2rfL!sl0M!sl;2]Q11g01OjS4yQ2ZO2O1S4zO4S4{eS4|Q4{g01Q1S4}p,2fxQ1Og01R>S4~Q37Q2\Q2ZQ2`Q2]Q2ZO1O3S50g01SJS51Q3dQ4tQ4zfM!tU&N!tU,S52Q2t!tV%Q2R!#xP%2RQ1XQ1Y!s2%O2dO3S53fPQ2Tg01TSS54Q3O!#~{8!#yl355O1S56Q2\Q3aQ2{Q2}O1!s4-|Q!#R3%57!s<-~O1S58!s7,30O1S59!s7-!sY$:!s7&!t\&!#{^'!#{p:BQ1:!tn1!tz1;!ti/33!s404!s405!s406!s407!s408!s409!s40:!s40!tL1<!s40=!s40>!s40?!s40@!s40A!s40B!s40C!s40D!s40E!s4+3N!s=-G!sK0H!s40I!s40J!s40K!s40LO1Q2]Q3aO1O3!s$US5<!s51=Q2]g01U]S5!v8$|Q3MO1S5?Q2\Q4qQ4r!s/&!~w+2}!$&<3!s%~!s%d_!zs=!s${S5@O4!vU4!}d%Q!sB8~!s=830!s=9!sk932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=%4sO3!s$cS5AQ2]Q4y!#4r$11Q4yQ4yO2O1S5B!sA2!s%%3aQ12O2Q13O2Q3a!sQ%CO9S5DQ3VQ4M!#><$VdS5EQ10!#c3$2S5FQ3cQ!s9,Q!sU$O4S5GO2Q1QQ5Fg01WnS5HQ1OQ!#>J$4iQ50Q51g01Y0Q2R!#>=$g01Z=Q12Q52O2Q4zO5S5IQ!#dF&8Q5GO3dQ4jg01Z]S5JQ14f0O1Q14f1O1!#bh&4f2O1f1f0!#pE%2Q1af3f!uQ$af3!#l4$S5K!#F$$!sI,!#N5%af2f0O2!sc&4f3O1!sA$!#lg%S5LQ5K!sB&4O1!t$$!sB&g01[ef2!tJ%f0n20!#mq&12!s-%0i2H2b!#mL$Hi2I2b!#Ol$Ii2J1n!s1$JS5MQ!uR45LpB112H!s+$I!s+$JS5Nf0Q1=Q2SQ1ZQ2RO1S5O!wo$2Q2R!wD%!uR$!sK%O!s1'5OO2O3dO4i2K1HpB212KS5Pf4f3!u4&L!#qX-g01\IS5QQ2rfN!#DY/O!#GA:5Rg01]OS5SQ5DO1S5T!wU%[Q2Y!#Sm$Q!$;U%^TS5Ug01_]Q3dg01`fO2S5VQ5T!#s\$`O3S5W!#q?/P!x1'X!#K3,1!tw%ajS5YQ1OfQQ5RQ5DO4!#sf1NQ53fQQ2TO5S5Z!$>U-ZQ3RQ!u/$boS5[!u/&\!$[4$1d2S5]Q5RfQg01e:S5^!sG&_O3!#s:%!#vv%!#rp%!#u:/!v[%O!v[0P!v[<`Q!vN0!uu2Q!uu'a!uu2Q!up%RQ5`!up7OQ2SfR!up&b!up5`Q!uc%Q5]Q5`fRQ!uQ:!#wc=PQ2SfS!t1&c!#wf1ifS!#w+'Q2jQ!#wB$!#vl:R!#vl4S5dO!$$//!vy-Q!vy0R!vy<e!vy@S!vy'f!vy9TQ5e!vy7QQ2SfT!un&g!vy5e!vy/efT!vy5!u@,R!u@0S!u@<hQ5Tf1!u@51R!#5:$S5iQ1RfT!uI'j!uI9UQ5h!uI7RQ2SfU!uI&k!s=+1!uI'h!uI/hfU!uI3!y<>TQ2SfW!t%&l!y<4W!y<NV!y<7m!y<0!vt%T!vt0U!vt<nQ5Tf3!vt86!vt%oQ1RfW!vt'p!vt9XQ2rfU!tB0V!tB<q!wF7UQ2SfX!vC&r!s=+4!wF'q!wF/qfX!wF4!u757!u7%sQ1RfX!u7't!u79YQ2rfV!u70W!u7<u!u77VQ2SfY!u7&v!s=+5!u7'u!u7/ufY!u71!yU>XQ2Sf[!t#&w!yU4[!yUNZ!v0%x!yX3y!yX0!ve29f1O2Q5xO3S5z!v\9\Q2rfY!v\0Z!v\<{!v\7YQ2Sf\!u[&|!s=+8!v\'{!v\/{f\!v\2!tX+]Q2rfZ!tX0[!tX<}!tX7ZQ2Sf]!tX&~!s=+9!tX'}!tX/}f]!tX/!x4>\Q2Sf_!s}%60!x44_!x4N^!~c66!$:&0!v'%_Q2rf\!v'0]!v';62!v'7]Q2Sf`!u+&3!s=+<!$%0+]!t,0^!t,<4!vU-64f`!vU1!tC0^Q2Sfa!tC&!$5++=Q1ZQ55O1S66!sE&O3S67f!#t_$0!sl&!sX3!tu%^!tu0_!tu<8Q56!tu+8faQ2]Q5>O1O3S69!t}9_Q2Sfb!t}&:!s=+>Q66!s=&!wr'ef0O1Q67Q5MQ!#FJ&!#`j$55!$Yf$6;Q66!#FP%55!#FP16;!#FP'66!#FP%!#FK$!}c'!sr,!#a^%55!#a^$6<Q66O3g00FSS6=Q1>Q66!yh$!uA0aQ2Sfd!u&$!s:+@f0!s9&O3i2L1b!w4$LS6>f1Q6;f0O6!sl2`Q2Sfc!v/&?!s=+?Q6;!s=&O3g01gjS6@!#3j%@!$0P%2F!u2'DQ2F!u2&AQ2YeS6BO2S6C!xA,a!xA0b!xA<Dg01hHS6EQ5=Q6BO2!xN$1ZQ5;O1S6Ff<Q6BO1S6G!w?$>Q6FO2O6!vr&6CQ6FO3g02P;fffefdQ2kfAQ!vc%1Rfb!$Op%>!sW%f0!$O{-!vJ%fUQ!$B_$nO2f9Q1n!#w3$Q2[Q1nQ2_!#AI$O6!s{0o!s{5!$D|$!sz&Q!sz&o!sz%o!sz-o!sz-S6Hf`!t#&6F!sx1g02QPQ2kO1O1S6I!t%'!u}'IO2Q2cf0O6O9!#50=BQ6<Q1>eff!yO1!$bX&2V!#i-,V!xB$Q1>eS6JQ2iff!#5O>!#MP+Q!$az$6AQ2^!#;v$`!$Cl'!#5l$Df!$?U=!u5>CQ6;fg!u13!#7<$g!#7<ME!tN=!tL>eQ2Sfh!|:&K!tO4h!tONg!#8e6L!#J`5!tP1EQ6;fi!uv9i!tMNG!uv7!t=5FQ6;fj!t=11!t=&j!t=H!#I^$H!t=5!w,>iQ2Sfl!w,&M!u^4l!tG4S6N!ua=k!w07O!#Az0!tM0HQ6;!tM&!s:+3Q2WQ!t49!#HB$K!t45g01f>S6P!u];lQ2Sfo!u]&Q!u]4o!x=Nn!uZ7R!uZ'f5Q3\!tK2kQ2Sfn!tK&S!s=+5!tK&n!tK9S6T!ut3sQ1Rfm!tN7Ug02RbS6VQ1OQ!t2-JQ6;!tI&Q6Tf:f1O6!sz&!#6Q'Lf1O2S6W!#5Y/Rfnf2!t6%!#:s$XfDf1f0O2S6YQ5s!#[e%2O6i2M3Hr!#?Q$Mi2N2!s2&NO4O4i2O4Hfr!v;%Oi2P4Hms!s4%P!sg%n211100001012!s/$0!sf%Ki2Q2R!sR%Q!sR'0!sR-!#_1$i2R1epB212Ri2S2A!$$9$Si2T3Hms!s3$T!#>J$i2U4__rc!s4$U!s~$Ti2V4Hinv!s4$V!t`EW3Hfr!s3$W!sSEX2H!$q7$X!sRC!yR&!u[<!uV'Y4Hso!$&w$Yi2Z3Hfb!s3$Zi2[3Hv!s3%[i2\5Hpin!ut%\i2]4Hsc!sk%]i2^3Hs!u{%^i2_3H3!w&%_!#bD$iQ2nO1Q2o!$K3$Q2yQ4iQ2zQ!$LF/6ZQ!$LF,iQ3SO1!$K{/6ZO4eQ3TO6Q!$Ki3!sc,O3S6[O4S6\eQ6\Q!$Kd$3ZQ6[!$K,2!sM%]eQ6]Q!$HY$!$%A$!$$V$4|Q4{Q!$#T+Q!$#O-4iQ!$#O+6^Q!$#J0!$#81!#~v%Q!#~q2!$ym$!$xX-6_O1S6`Q!#xu'!#~g,!#~Z'!#~R'!#~J'!#~B8!s%/!t?$3j!#u956aO1Q!#yC16b!#HX&Q5?Q!#l[,!#lK,5CO9S6cQ6[Q4MQ!#kn3!s@$O4S6d!#kn&Q!#ki1!vT%!#kI/6d!#kI$Q!#gU<Q5!#eR$SQ6cO1S6e!#fy7Q5UQ5VQ6e!#fe+6fQ!#fQ3Q!#fL,6c!#NN'!#f87Q5[!tA&g!#QG'RfQQ5^!s=&hO!#f%H5`Q!u+06fQ!#eC?!tg/!#e/7!t_-`fRQ!tW:!#=F5!#dsA!$\t,!#:X&!#dR:5e!uJ5!#cl>!uJ/!#cX7!uJ-efT!uJ5!tF'hQ6e!#c-,6fQ!#bi?!tF/!#bU7!tF-hfU!tF3!vb7!#bA@!vb7!#ax35nQ6e!#aN,6fQ!#a1<5q!u<0!#`K7!u<-qfX!u<4!t4,!#`-;5u!t40!#_H7!t4-ufY!t41!vH7!#_4@!vH7!#^h36fQ!#^T<5{!u&0!#]n7!u&-{f\!u&2!#]n,5}!sr0!#]07!sr-}f]!sr/!ut6!#\tA!ut6!#\S962!th/!#[m564!th-64f`!th1!s]%!#ZU1!#9n$i!#[/,j!#[/D68Q6`!t7$!#ZK2!#Z70i!#Z78j!#Z746_!#Z7%kQ6i!#Z7%6_!#Z72k!#Z7+i!#Z7<!sr$!#Rg%6_!#X'%lQ6iO3!#TO&iQ!#YM$k!#YM,!#Y90k!#Y9'Q!#Y4$!#Xa'6DQ6EQ6b!#X2/6aO1S6mQ!#X'+m!#X'1mO3g02SjfeQ2mfAQ6Hf0!$Il;!$I`-!$Ix/!$Il[0Q4SQ46!$Il-Q!$If1g00]3!zI$!$Im+!$IV9!$IS?bQ4c!$IN%6aO2S6n!$IQ%!s^A6nQ4lg00WR!sl$!$J6$!x`$5Q1{O1O3!sm&O7!$J0:Q!$GY&!tG$Q1^Q6aQ45O!|V$!sI$!$IT~!$ITE!to,2m!to%2m!to&ef]O7!#[E@l!#[E86Jg02=3S6offQ!%E4+21O2O1S6pg02>6Q31!tB$S6q!~q-Y!|G'R!#NL&rQ1RfC!$-$$!#Z|Pk!#Z|76ofgQ6pQ!tE8!t<%D!t<7!#6G6!#ZV@!#6G6!#Z5Gk!#Z576ofi!u/BF!u/1!t'5FQ6k!#Y{76ofj!t'<1R!$2I$!#[4$!t1-!v27!#Y[@!v27!#Y7Ak!#Y78ofl!u#?5!u#'J!u#0!#Y94!#X}A!u#7!#X\7!#XHA!sn3S6sO3Q6UQ!#Wz6k!#Wz's!#Wz56WQ6XQ!#WM'O1O!$Vx$M!s+$NO4O4!s0$O!s+$!#W-+0!#TK=Q!#TKB!s+$S!s+$!#Vn%!s+$!#Vf%!s+$V!#U]GW!sLH!#VQi!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!sp$_f0O1n10212L1!vI$21112R1112J!sN$L!s+$N!#3y=DQ2SfG!}p62XfG!xy+fEO!%32=F!#iC>ei2`4HdZ!wM%`i2a2_H!sC$ai2b3K1!sP%b!v47!vZ/i2c3K1!s3%c!sSEd2K!t#%d!sR=i2e3HK'!tg$ei2f2W!ts%fi2g3Hop!sf$gi2h3H25!s3$hi2i2H!zr%ii2j2H!xB%ji2k4regs!s4$ki2l2!se&li2m2o!#t5$mi2n1m!s1$ni2o2SV!s2$oo").
Qed.

End Walk.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
