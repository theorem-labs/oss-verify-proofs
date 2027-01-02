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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_2 () := KReplay.lz_vm "#$b7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t_G1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6U5If6_16KREGS6C9!spU3J6S:InffastCtx6ffx_of!tbW8ZlibSpec6zmodel<InflateState:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addr!wa`3IS6:is6_LENFIX!srd;is6_DIST!ssZ!wfGcode!wf|code!}425Logic2eq00C8!tEVPropExec4getrK!#3kC1!#3k=Z!#3F-!tk-4True01C!t'@4BvWf!z:W2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2le!uO@1!s`>t!sB<3add!xzg;!xz&Fast6x_last!s}s5x_en!t{t7x_wnext!vz@3!v^<4lxor!y&e5zaluwK!#9l?5Instr5aluop!#;$3!|r'x00I!|rV6CatSim6msteps00!#4v\D6U6Segs6u8s6u_segs!~Samk!yaY!t]37s6u_romC;!#7I]5If6_23FXG5d1_pc!#?N;4bool00!y0Z9!y0%Tac6reg_inK!t6<list!#5'3!sF31K!tvA2!{F<8eqb_spec!{h>and!u~<7reflect!#5/=3eqbC!tn<negb!u4,5Lists7ListDef6Forall02I!w,Y6!w,%8sidecond!wv\!so+c_denot!xed3mkE!v2<3app!yoeNoVals!snd2F!{Ke3F0'K!x1j1!#6CF;branch_!sX$2K!#7ec4expr06!sok!~,=3nat!sEC1!tUk1!#@zeed!}sC1!}&a9scs!}'j=!t`%_of_revK!#C&;1!#<j7!#Dq$!{se7pins_ok!#9Q<prod00I!xTj0K!t7A1C4!#7_%9micromega9SatDivModCZ_mod_nonneg!s,&!#88;6modulo!sF<>pow_pos!snC3pow!sC<:pow!sg'!#LSr7is_bits!y282eq!y14!vk,:comparison!#;R=7!sL%eI!w:5:ZM!s1';!s\%!uH$!#Wp-!#>:70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKi!#?+=4uni!t\?4ki!#8I$!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Cl=!v>$!uvG3!sj<!#^X&2!wk<8B!sl&C!z\@CZ!sT$Checker_sound!#EVA1!sxA=!sx0C!zp<4find!w5I5!#:zevv!#8;c8vb_goalsI!#=i?!#9Ld8f!t7&!sperg!u%&!#=N_6region!uQf;symex!y~%!#e=ffastC6!#=^dNoReads!#FW`9sym_state01!w7bsentry!#>w[!t_5!#MDa3run!xke!uK$!t_%!#MG;6length!#la=N00!#a2@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~Pe7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#L+_!v2+_logC!#Em68eq_ind_r!#F39x!#tKg<!#tK$_frame!y?d:!#^4$_sub!uJ83not!#AfD!#B1E7!{:e!#;U%!#85`!#;T&!#Rka7flat_ok!#\%<sn!|Hcsok!t0@fst!#|+:?!s<2>Riscv!sE+8store_ok!#Kx?1!wyd>!#>o%!t<&!#D~5;ZifyClasses;rew_iff_rev!#UO2Peano2le!#LH7!sk/5mkrel!#Rw<of_na!#q\34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#388!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!y0@!#q\<6to!v~7!#VO+sub!ymd6NoDir!#Cva!#C+&1!#pCV7CatExec6wbytes!}=K6BvBase=Z_to_le_!sc%!#Y2r3BAD!#:?;tra!#>Ub6sr_ge!#ylg6ZIface3ar!#x%W3J6U!$0<-MEMINV!tgn7arr_len!wjt9ic_outbuf!#>Q_8InflCtx69msg6!$03$!vfe:FINV_map_Z!stf3FF1!smf9MEMI_FINV!uXpS!yDn8MSG_NULL!sznJMSG_incorrect_header_check!t4nNMSG_unknown_compression_method!t8nG!uF%valid_window_size!t1nL!uC/!vO&flags_s!#4do!uA$!wW'rc_mismatch!t1nF!vL/block_typ!vKoP!t0/store!t7'!#Ty$s!t:nWMSG_too_many!t-&_or_distance_symbols!xzs!uU'code!uM'!xzrM!wo0it!uT'repea!t7oU!uG4missing_end_of!x'%!t?nO!t?/literal!vczI!t9/!y''!t3s!uF>_!$BNj!uF?!t3sQ!t38too_far_ba!x{pH!#:+0data!#:&s!#;81!wa'!t4r7MSG_ERR!syn;Z_NEED_DICT!s}n<Z_STREAM_END!uxoZ_ERRNO!syn>!ty,RROR!u{qDATA!s~t;Z_MEM!s}wBUF!s}&<!s}U!$@U54Walk7blk_MSG!$AQi7brk_mem!#zIC1!u;o8!u;$ODE!#T$WStoreOk<!#T$$_grow!$F6W!$Go%<!$Go$!#Rv%!wqoeob_mem!#Sr]Aux3sep!zVg!#Q3/4TYPE!zUqrk_msg".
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
  | Some a => wbytes (wbytes m0 (zw (ZP + 48)) (Z_to_le_bytes 8 (msg6_addr a))) (zw (S + 8)) (Z_to_le_bytes 4 md)
  end.

(* [comment removed for export] *)
Definition refill2 (inp : arr) (fin hold bits : Z) : Z * Z * Z :=
  if bits <? 15 then (fin + 2, hold + (arr_get inp (fin + 1) * 2 ^ (bits + 8) + arr_get inp fin * 2 ^ bits), bits + 16)
  else (fin, hold, bits).

(* [comment removed for export] *)
Definition dl_pc (op : Z) : word := if op =? 0 then ((waddr! (AddrU.f_inflate_fast + 0x220)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x1d4)) : word).

(* [comment removed for export] *)
Definition d1_pc (op : Z) : word :=
  if negb (Z.land op 16 =? 0) then ((waddr! (AddrU.f_inflate_fast + 0x244)) : word)
  else if negb (Z.land op 64 =? 0) then ((waddr! (AddrU.f_inflate_fast + 0x730)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x1e4)) : word).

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
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_L0 : forall SV m ob fin hold bits regs,
  KR regs -> MEMI SV m ob -> getr regs 9 = zw 14 ->
  getr regs 16 = zw (I0 + fin) -> getr regs 14 = zw hold -> getr regs 15 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := refill2 (ic_input c) fin hold bits in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x160)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x194)) : word) m s6u_rom)
    /\ KR R /\ getr R 16 = zw (I0 + fin') /\ getr R 14 = zw hold' /\ getr R 15 = zw bits'
    /\ (forall r, reg_in r [5; 6; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H9 H16 H14 H15 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'. kr_destr HK.
  pose proof Hinp_b as Hinb. unfold refill2. clear_layout. clear HM.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    symex s6u_segs fastC6 20%nat [false; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(16, EAdd (EVar 32%nat) (EVar 33%nat)); (14, EVar 34%nat); (15, EVar 35%nat); (9, ELit 14); (18, ELit 2); (8, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (37%nat, 256); (38%nat, 256)] NoRegions
      [I0; fin; hold; bits; x_lmask X; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x160)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8)).
    { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (16%bv : reg) as A16. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A16; f_equal; lia|].
    split; [rewrite A14, Z0, Z1; f_equal; lia|].
    split; [rewrite A15; f_equal; apply lor_16; lia|].
    split; [fr_weak Hfr|].
    pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)).
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)). nia.
  - symex s6u_segs fastC6 20%nat [true] NoReads
      [(16, EAdd (EVar 32%nat) (EVar 33%nat)); (14, EVar 34%nat); (15, EVar 35%nat); (9, ELit 14)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)] NoRegions
      [I0; fin; hold; bits] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x160)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 16%bv eq_refl); exact H16|]. split; [rewrite (Hfr 14%bv eq_refl); exact H14|].
    split; [rewrite (Hfr 15%bv eq_refl); exact H15|]. split; [fr_weak Hfr|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_D0 : forall SV m ob hold bits regs,
  KR regs -> MEMI SV m ob ->
  getr regs 14 = zw hold -> getr regs 15 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  let idx := Z.land hold (x_lmask X) in
  let here := code_at s (is_lencode s) idx in
  idx < LCN -> code_bits here <= bits ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x194)) : word) m s6u_rom) (mkst R (dl_pc (code_op here)) m s6u_rom)
   /\ KR R /\ getr R 5 = zw (LC + 4 * idx) /\ getr R 13 = zw (code_op here)
   /\ getr R 14 = zw (hold / 2 ^ code_bits here) /\ getr R 15 = zw (bits - code_bits here)
   /\ (forall r, reg_in r [5; 6; 13; 14; 15]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here) /\ 0 <= bits - code_bits here < 64.
Proof.
  intros SV m ob hold bits regs HK HM H14 H15 Hbits Hhold idx here Hidx Hcb.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  assert (Hidx0 : 0 <= idx) by (subst idx; rewrite Hlmask_eq; apply land_ones_range; lia).
  (* [comment removed for export] *)
  pose proof (ctab_read_bits s6u_segs m LC LCN (code_at s (is_lencode s)) idx (idx * 2 ^ 2 + LC + 1) Htab ltac:(lia) ltac:(lia)) as RDbits.
  pose proof (ctab_read_op s6u_segs m LC LCN (code_at s (is_lencode s)) idx (idx * 2 ^ 2 + LC) Htab ltac:(lia) ltac:(lia)) as RDop.
  assert (K20' : getr regs 20 = zw (x_lmask X)).
  { destruct HK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K20 & _). rewrite K20, Hlmask_eq. apply zw_negmask. lia. }
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here) = hold / 2 ^ code_bits here) by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  pose proof (lc_pos_even C) as [HLCp HLCe].
  pose proof HK as HK'. kr_destr HK. clear_layout. clear Htab HM. unfold dl_pc.
  destruct (Z.eqb_spec (code_op here) 0) as [Hz|Hz].
  - symex s6u_segs fastC6 24%nat [false; false; false; false; false; true] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(30, EVar 32%nat); (14, EVar 33%nat); (15, EVar 34%nat); (20, EVar 35%nat); (24, EXor (EVar 32%nat) (ELit (-1))); (26, ELit 1); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256)] NoRegions
      [LC; hold; bits; x_lmask X; code_bits here; code_op here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x194)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_D0a" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (5%bv : reg) as A5. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A5; f_equal; subst idx; lia|].
    split; [rewrite A13; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex s6u_segs fastC6 24%nat [false; false; false; false; false; false] [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(30, EVar 32%nat); (14, EVar 33%nat); (15, EVar 34%nat); (20, EVar 35%nat); (24, EXor (EVar 32%nat) (ELit (-1))); (26, ELit 1); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256)] NoRegions
      [LC; hold; bits; x_lmask X; code_bits here; code_op here] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x194)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_D0b" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (5%bv : reg) as A5. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A5; f_equal; subst idx; lia|].
    split; [rewrite A13; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_LIT : forall SV m ob idx fout regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  getr regs 5 = zw (LC + 4 * idx) -> getr regs 22 = zw (P0 + fout) -> 0 <= fout < ON ->
  let here := code_at s (is_lencode s) idx in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x220)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
   /\ KR R /\ getr R 22 = zw (P0 + (fout + 1))
   /\ (forall r, reg_in r [5; 13; 22]%bv = false -> getr R r = getr regs r)
   /\ MEMI SV m' (arr_set ob fout (wrap8 (code_val here))).
Proof.
  intros SV m ob idx fout regs HK HM Hidx H5 H22 Hfout here.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (ctab_read_val_lo s6u_segs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (Z.mod_pos_bound (code_val here) 256 ltac:(lia)) as Hvlo.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kr_destr HK. clear_layout. clear Htab.
  symex s6u_segs fastC6 20%nat [false] [RVal (EVar 35%nat)]
    [(5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (22, EAdd (EVar 34%nat) (EVar 36%nat)); (18, ELit 2)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 256); (36%nat, 2^32)] NoRegions
    [LC; idx; P0; code_val here mod 256; fout] NoVals F0 F0'
    (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x220)) : word) m s6u_rom) R HR Hfr Hms.
  all: try side. all: guards.
  all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LIT" G end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  symex_reg HR (22%bv : reg) as A22.
  split; [rewrite A22; f_equal; lia|].
  split; [fr_weak Hfr|].
  rewrite <- wrap8_mod256. apply (MEMI_store_out1 C); [exact HM | lia | apply wrap8_range].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_D1 : forall m op regs,
  KR regs -> getr regs 13 = zw op -> 0 <= op < 256 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x1d4)) : word) m s6u_rom) (mkst R (d1_pc op) m s6u_rom)
   /\ KR R /\ getr R 13 = zw op
   /\ (forall r, reg_in r [6]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2 ()) [] "#&xsp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;g003;Q!t<$3gS1<!t3$!t'&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Vp,1sp,1cp,1rO3S1Ag006`S1Bp,1sO1g008<S1C!s4+9YS1Dg00:gS1Eg00<3S1Fp,1Sg00=@!sM%O4S1GQ1DQ1EQ!sC+>\!sC,Hf0O<S1Ig00@9S1JQ!ut$@SS1Kf1g00AUS1LQ1>g00B8S1MQ!ub&<!ue+NO1S1OO1S1Pg00BVS1Qg00C2S1RQ1>Q1PO2dO3O2g00CUS1Sf2O1O3g00DZS1Tg00E5S1Ug00EQS1Vf!sP%EoS1Wf3Q1M!x0'8!t<%XO1S1YO2O2f2Q!vtBQ1AQ!v\'Q!vW'Q1GQ1Hf3O<Q1TQ!ug$Q1Kf4Q!u]$!t?'!uR&ZQ1QO3S1[O2Q!t,$spO1O3!s`?!xl$\O1!s`&]!s`'ZP!s`@<!s`$!s]+^!s]&1S!t>C!wE$_!s_+`!s_$g00FKS1a!v/$g00FhQ1AO1O2O1S1b!tUA\!tU-c!st$Q!so$P0g00H?!so-d!thA!y<%!y?,e!|W%!t%&f!tw'IU!sy%1S1g!swA<Q1eO1S1h!sm-i!tp&GO1S1j!uPAhO1S1kO1S1l!sd&m!sd&HO1S1n!sd>5O1S1o!s\&p!u1'JmS1q!uV+r!u4D4O1S!}/$!u4't!tN&ZO1S1u!u4AsO1S1v!sa+w!sa&!sC%k!tQ%xO1S1y!snA5!tN-z!sk&lO1S1{!u6A!y-/|!ux'KKS1}g00Kig00M1Q!v,&!},+O3!s9'!yI%~!t2A_!t2,20!tj&}!}h$!sk-2!|VB!sk/2!sk,H!sk13O3!tU<O!sh-4!w-,!xV%25O3O2!s$=g00M]S26Q1?!s%$Tg00N7S27g00O;S28g00PHS29p,2fxf6!tI$9!|C4!s/+<!s>'!s8+v!tV%:!s,%;!|e%O1S2<!s1'!s5%=!u9&>f8g00QJS2?O5Q!tG'0g00RVS2@f7O1f8Q2?O5!vw&I!v}00!v;'P!sv&AO2S2BQ1Sf7!xP%0Q1>O1S2CQ1Jg00ScS2Dg00TCS2E!t6$UKS2FQ2C!w,-N!w$&g00UkS2GQ2CO1O3S2H!va$VKS2IO3S2J!tW,2f1O2S2KQ1Kf8f1O2O3!#=+$i201rpB1120!wJ%i211RpB0121O2f!xW-6Q!#7r?7Q!#7W?7Q!#7?>7Q!#6|$b!s>5cO2Q!#6,37Q!#5[$g!s>5iO2Q!#4|37Q!#4^$n!s>5pO2Q!#4-37Q!#3f$u!s>5wO2Q!#3-37Q!~n%{!s>5!~N$!}r37Q!}Z$!}E47Q!},$!|p17Q!|X$!|KC!so08!wTA8!wT@8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT78!wTGQ!#4r,Q27Q28!#3B':Q2>f<Q!#3V0Q2@f;O1!s>&!tU&!#3Q,!#39$;!wp$2CQ!~8+!~/%<!~//!~&/!}}+0!u6,:!y0A;!y0@;!y0:;!y0:;!y0:;!y0:;!y0:;!y0:;!y0:;!y0:;!y0:;!y0:;!y0:;!y07;!y0H!sm/<!w3@<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w37<!w3E!};>>Q2>f@!};6?O1!s>&!tS&!};4?!};:@!};O>!xg@?!xg:?!xg:?!xg:?!xg:?!xg:?!xg:?!xg:?!xg:?!xg:?!xg:?!xg:?!xg7?!xgF!sk/@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk7@!vkC!|R>BQ2>fD!|R6CO1!s>&!tQ&!|R4C!|R:D!|ROB!xG:C!xG:C!xG:C!xG:C!xG:C!xG:C!xG:C!xG:C!xG:C!xG:C!xG:C!xG7C!xGD!si/D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ7D!vQA!{p>FQ2>fH!{p6GO1!s>&!tO&!{p4G!{p:H!{pOF!x,:G!x,:G!x,:G!x,:G!x,:G!x,:G!x,:G!x,:G!x,:G!x,:G!x,7G!x,B!sg/H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v77H!v7?!{<>JQ2>fL!{<6KO1!s>&!tM&!{<4K!{<:L!{<OJ!wk:K!wk:K!wk:K!wk:K!wk:K!wk:K!wk:K!wk:K!wk:K!wk7K!wk@!se/L!uu:L!uu:L!uu:L!uu:L!uu:L!uu:L!uu:L!uu:L!uu7L!uu=!z`>NQ2>fP!z`6OO1!s>&!tK&!z`4O!z`:P!z`ON!wQ:O!wQ:O!wQ:O!wQ:O!wQ:O!wQ:O!wQ:O!wQ:O!wQ7O!wQ>!sc/P!u[:P!u[:P!u[:P!u[:P!u[:P!u[:P!u[:P!u[7P!u[;!z+>RQ2>fT!z+6SO1!s>&O!z+:S!z+:T!z+OR!w7:S!w7:S!w7:S!w7:S!w7:S!w7:S!w7:S!w77S!w7<!sa/T!uA:T!uA:T!uA:T!uA:T!uA:T!uA:T!uA7T!uA9!yP>VQ2>fX!yP6WO1!s>&!yP;W!yP:X!yPOV!vu:W!vu:W!vu:W!vu:W!vu:W!vu:W!vu7W!vu:!s_/X!u#:X!u#:X!u#:X!u#:X!u#:X!u#7X!u#7!xt>ZQ2>f\!xt6[O1!s>&!xt;[!xt:\!xtOZ!v[:[!v[:[!v[:[!v[:[!v[:[!v[7[!v[8!s]/\!te:\!te:\!te:\!te:\!te7\!te5!x@>^Q2>f`!x@6_O1!s>&!x@;_!x@:`!x@O^!vA:_!vA:_!vA:_!vA:_!vA7_!vA6!s[/`!tK:`!tK:`!tK:`!tK7`!tK3!wd>bQ2>fd!wd6cO1!s>&!wd;c!wd:d!wdOb!v#:c!v#:c!v#:c!v#7c!v#4!sY/d!t1:d!t1:d!t17d!t11!w0>fQ2>fh!w06gO1!s>&!w0;g!w0:h!w0Of!ue:g!ue:g!ue7g!ue2!sW/h!so:h!so7h!so/!vT>jQ2>fl!vT6kO1!s>&!vT;k!vT:l!vTOj!uK:k!uK7k!uK0!sU/l!sU7l!sU,!ux>nQ2>fp!ux6oO1!s>&!ux;o!ux:p!uxOn!u17o!u1,g00VkS2Lg00WMS2MfqQ1MQ16O1S2NO2S2OQ1VO2g00WkS2P!sj$;Q!s<%3g00XNS2Q!s6&!t7$QQ2MfrQ2NO2!s:$Q2DQ!s^,Mfs!sA+!vU?uQ2>fw!v=$S2R!vX/D!$Dq$XkS2Sf2O1!$569!$59'!s+$!$4t+!$4q0T!$3y%U!s~%Q2S!u7&v!sw$8O1S2V!u?&S2W!t<62!$6@,!s//<Q!$6?$!tF9X!tF&Y!u4<!$6k2!$DY%2[n010!s#$20000S2\!s701!vS&!yj;v!yj:w!yj9S2]!ym-1!x4,t!x4,S2^Q2LQ2MfuQ2!vF$_!xg&!xd+_!x]&Q!s1&!y?$W!y03wQ!w2'!y0?yQ2>f{!y0&`!y03Q!y'&2YQ!vI3!s[&!v8;z!v8:{!v8;a!v89x!u<,S2bg00YIS2cg00YjS2dg00[3S2eQ28fzg00\:S2ffxg00]?S2g!sj$FQ1;fyQ2GQ1;O!$L:$]\S2h!s0$^dS2ig00_hS2jO4S2kO3S2lg00`mS2mQ2Ig00b6S2ng00bhS2og00d1S2pg00e:S2qQ!s%~qg00eYS2r!zs%sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3Cg00f8S3DQ2NO1O2S3EQ3DQ1VO1O4S3FQ2FQ2dQ!vp$Q2nQ2oQ3CQ3DQ2V!sU%G!sU/HQ2GQ2dO1O3S3If4!x}%g00gAS3JQ2kQ3EO2Q!s1&!s^&2S3KO3eQ!x|&!sA$FO4eS3LQ2c!tL$lQ!t%,!#7|%;!sl'GO2Q3KO3S3M!sj1HO4eg00hFS3N!sl%O2S3OO6O6g00hgS3P!sS+!u\%3FQ3IO3O4S3QeQ3Qg00ioS3R!sd$!t$${Q2ffyQ!z`/z!z`,Q2hO3Q2iQ!zQ$3SO3S3T!t&'H!t3,!vC-UO3S3Vf0O4Q!t]%{Q3SQ3VO4S3WeQ3Wg00k>S3X!#:T+zQ2AO2S3YQ1Sf{!|$&kYS3ZfxQ1QO4!~1,!sJ$!vG$ffz!u+0{!u+,S3[!u/2\Q3CO2!uH$3ZO2S3]eQ3]eg00l5S3^Q3\fzQ2Fg00m>S3_!xQ%m^S3`O2S3ag00ngS3b!wk$`Q1PQ3CO4Q2GQ3a!t?%cO3S3deS3eQ3dQ3X!u$$UQ1Vf|O2S3fQ1Wf|Q1YO2S3gO2Q3ZQ3XQ3fQ3gg00oGS3hp,1SQ1oO2S3i!sb%p,1SO2!s2%!s@&j!s4%g0108S3k!sZ+O2!#4v'000S3lg010XS3mQ1ZQ1xO2S3nQ1W!so$!uw$o!s}'xO2!s?%g011@S3p!sX,q!s|'S3r!s/'s!s^'!sl$tQ3Zg011]S3u!s^%f1O3pB0000i222HapB0122S3vQ!sS$!sd&!t%,pB1!sF$wQ!tz&MQ1!~]$!tP$yQ!tw+3!tw+Q!tr%!sH%z!tr,{!s/'|!t:&!tb%3!tb-!t\'}!t\1z!t\3~!t\&2VO2S40!tT,!#8Q$!tT-!sH%1!tT+4!s/+3!tT02V!tT444!tT0!sk,!tT&45!v2'lO2S46!tT,1l!tT2!sH%7!tT,8!s/'9!tT01l!tT5:!tT17!tT3;!tT'!$^G%O2S4<!tZ-!s=+!t`1!sT-=!tf,>!s/'?!tf1!sT&!tl5@!tl1=!tl3A!tl'B!t>,B!tl-B!tl9!sT-C!tl,D!s/'E!tl1B!tl;F!tl1C!tl3GQ3hp,2ZP!}u%4H!~7'2ZPO2Q!~,'Q3k!sL,!~%24I!uX%g012AS4J!u/,K!u],!s=,!u]0!sT/L!u],M!s/'N!u]0!sT'!u]5O!u]1L!u]3Pf1g013ZS4Qg0144g014ZQ!#3+%O2Q3oeS4RO1S4SQ4Mf5Q!s3%TQ4Df8!s3&UQ4>f;!s3&VQ48f>!s3&WQ42fA!s3&XQ3{fD!s3&YQ3rp-0Q1;Q2Gg015;S4ZO1g015gS4[Q!s3&6GQ1;f!u|$\g016eS4]Q1;!sB$7CS4^g017gS4_!s;'8RS4`g0191S4aQ4ag019QS4bg01:1S4cQ!sQ&Q4`Q!sG$Q!sB%US4d!sB:;9S4eQ1;g01;dS4fQ1;!#N>%1<Gg01<n!s8$3O2S4gO4g01=QS4hO7S4ig01>1!s~7f3O6S4jO7g01>US4kQ4aO1Q4iO8g01?7!sZ,bO2S4lg01?Yf0f2Q4QQ2Dg01@KS4mO2S4nQ1J!s9&kf0f2O2Q4mO3dg01AW!t{%f1O3O4S4oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yd$6i274__p!s4%7S4p!x/&!#;w'0O2f1!#;=&f!#5k06!s+$7S4qf0Q1Wp+01UQ1YO2!s0$p+01QO3i287__arith!tO$8i297__sat79!s7$9i2:!s7&7!s7$:i2;!s7&5!s7$;i2<!s7&3!s7$<i2=!s7&1!s7$=i2>!s7%6!s{%>i2?!s7&6!s7$?i2@!s7&!s{%@!s='A!s=&!tK%Ai2B!s7&8!s7$B!sv'C!t@&0!s7$C!tF'D!s=&2!s7$D!tn'E!s=&4!s7$E!u>'F!s=&!tc%F!s+$:i2G!s=&!tA%G!s+$9i2H!s=%8!tA%HQ3iQ3lQ3nQ3sQ3vQ3wQ3yQ3|Q3}Q3~Q40Q43Q44Q45Q46Q49Q4:Q4;Q4<Q4?Q4@Q4AQ4BQ4EQ4FQ4GQ4HQ4IQ4KQ4NQ4OQ4PQ!~o$Q!~h$Q!~a$Q!~Z$Q!~S$Q!~L$Q!~E1!~3$Q!~;&Q4\Q!~&&Q4^!|17Q!}d9Q4jQ!}b9Q!}]$Q4gg01B6Q!}`&YO2O4Q!}F%rO7Q!|y+rO8Q4lQ4o!vO$!yC%!wH%5!{V%!{N's!{N+f1Q1Wf0!s{%2Q1Wf1!{&%!{N6tf0!#9%%+01U!{N1!t4$!x-%!zA%:!xb%!y#%!s+$=!s+$>!s+$?!s+$@!s2-A!s+$B!sJ-C!s\-D!sn-E!t$-!yY&!s+$!yN&!s+$HO4!#H{+!~'&g01B]S4uQ2ff{!#H}/|!#K':4vQ3BO2S4w!#:k$4w!vG'3ZO2S4xeQ4xeg01CbS4yQ4vQ2FQ3_g01DlS4zQ1;O2S4{Q3bQ!s4$Q3BQ1YO4S4!tA$4{O1S4}O3S4~O2S50eS51Q50Q1QQ3ZeQ3ZeS52g01EKS53Q2ff|!u-0}!u-;54Q4}O2S55eS56Q55Q1Qg01FUS57Q28p+01@Q2ff}!su0~!su:Q2G!uK%G_S58Q2DO2O1S59O4S5:eS5;Q5:g01HfS5<p,2fxQ28g01J3S5=Q36Q2FQ2DQ2I!s/-GQ2DO1O3O3S5>g01K=S5?Q3cQ4~Q59f~!t`%!tv&!#Ma'5@Q2h!td%Q2=!#]l%2=Q1QQ1R!s2%O2dO3S5Ap+01AQ2?g01LFS5BQ3DQ2ZO1S5C!wj$`Q2pQ2rO1!s4-qQ!#VQ%5D!s<-sO1S5E!s7-tO1S5F!s7-uO1S5G!s7-vO1S5H!s7&3!s@/x!t?0y!s40z!s40{!s40|!s40}!s4+3!uD-30!sK/31!s402!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40AO1!zW$`!y^%!s$QS5I!s73J!#C=$MPS5KO1Q2qQ3BO1S5LQ2FQ4{Q4|!s/&!~'+2r!#ey0!s%~!s%gXO1!s$~!s$8S5MO4!vU4!|v%Q!sB8s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!v`932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=%4}O3!s$cS5NQ2GQ58!#4r%_Q58Q58!#<F$O!sA2!s%&`Q1;O2Q4zO2Q3`!sQ%PO9S5QQ3VQ4Q!#=9$NWS5RQ4[!#d1$2S5SQ3bQ!s9,Q!sU$O4S5TO2Q1JQ5Sg01OaS5UQ28Q!#=G$4mQ5>Q5?g01PcS5VQ2=!#=2$g01R0S5WQ1;Q5@O2Q59O5S5X!#eJ'8Q5TO3dQ4ng01RPS5YQ10f0O1Q10f1O1!#dk&0f2O1f1f0!#y#%;g01RnS5Zf3f2O2Q!s/$1O2O3S5[!#Eb$!#hf%5Z!%%y$!s/%0O2!sh&0f3O1!sA$!#pT%S5\Q5[!sB&4O1!t$$!sB&g01SXf2!tO%f0n20!#q{&12!s-%0i2I2b!#q2$Ii2J2b!#P3$Ji2K1n!s1$KS5]Q!uW45\pB112I!s+$J!s+$KS5^f0Q19Q2>Q1SQ2=O1S5_Q4QQ1;Q2=!wO%!uR$!sK%!uT$Q19Q5_O2O3dO4i2L1HpB212LS5`f4f3!u4&L!#ts-g01T<S5aQ2f!#Aq%!#Cd+!#AG%!#D^9bg01UBS5cQ5QO1S5d!w`%TQ2C!#T:$Q!%/'$1VGS5eg01WPQ3cg01XYO2S5fQ5d!#vn$IO3S5g!#u2-p+01Bf!zJ$hO3S5i!#Jy,0!u'%Y]S5j!#En%BQ5bQ5QO4!#w80!uF%!#C^$B!#w>$5k!#w>,!#kO$!u>$ZbS5l!u>&mO2O1g01[eS5nQ5b!se$g01\mS5o!sJ&pO3!#wZ%!$$o0!#xm/!vs+A!vs3B!vs<qQ!vf0!v55C!{I'r!v22Q!v,+CQ5q!v,:AQ2>!sI%!v,%s!v,5qQ!ux%Q5nQ5q!sv&!uf9!#{S<!u[&!t:$!$md$S5t!#{Y-[!s@,!#{>9!tH$O!#{A7!sb$!#{D95uO!$,E/!wP1C!wP3D!wP<v!wPCE!z_%wO3S5x!wS<EQ5v!wS:C!v?&E!v?&y!wS5v!wS/v!sv&!wS3!uX0D!uX3E!uX<zQ5df1!uX51K!#6G$S5{!ua&F!s5%|O3S5}!ua<FQ5z!ua:D!ua&F!ua&~!ua+1!ua'z!ua/z!sv&!ua1!z-AF!t2&!$kz$S60!z-4H!z-CG!z-=H!uy$61!z166!$4P0!wQ+F!wQ3G!wQ;63Q5df3!wQ86!tG%4!tV&I!~^&65!wN<I!tN&G!tN3H!tN<6!w~:G!vr&I!vr&7!vr+4!w~&66!w~-66!sS%!w~3!uL57!uL%8!uL&J!uL'9!uL<J!uL&H!uL3I!uL<:!uL:H!uL&J!uL&;!uL+5!uL':!uL/:!sS%!uL0!zJAJ!t0&!$k0$S6<!zJ4L!zJCK!zJ=L!v[%=!zJ7>!zJ0!w<29!s_%?Q6=O3S6@!w3<M!w3&K!w33L!w3<A!w3:K!v%&M!v%&B!v%+8!w3'A!w3/A!sS%!w31!tj/N!tj&L!tj3M!tj<C!tj:L!tj&N!tj&D!tj+9!tj'C!tj/C!sS%!tj-!xuAN!t-&!$iE$S6E!xu4P!xuCO!xu=!$ie9S6F!#4>0!vW'P!vW&N!vW3O!vW<G!vW:O!uO&Q!uO&H!uO+<!$-^'!sN&!t91P!t9<I!w//I!t'%!w/0!tR3P!tR&R!tR&J!tR+=Q1S!#`H$6K!sH,O3S6Lf0i2M1x!v=$M!sz&!s`3!u4+P!u43Q!u4<MQ5C!u4+M!tC&GQ5!}|$S6N!u<<Q!u<&S!u<&O!tZ+>Q!u4%!s@%!xV'ef0O1Q6LQ5]Q!#JA'[Q6K!#J9&Z!#J92[!#J9'6K!#J9%!#J4$!~v'!#dA$Z!#dA,ZO2dO3Q6KO3g01^1S6PQ1:Q6K!z>$!u93S!u9&U!u9&Q!u9+@f0!s?,O3i2N1b!wA$NS6Rf1Q2[f0O6!sx5R!sx&!$k_$S6S!sx+?!|F&!$ky&g01^OS6T!};>T!ss&V!ss&U!};4V!};CU!};=V!};;V!};'f@Q3X!z%'!v:-!tK&U!tK/!%en\@O<S6W!u2,!%8-$AO2S6X!u<&T!zJ%Y!u?01Kf!#N$$6Z!uH&U!uH5S6[O2S6\O2S6]f0Q3XQ6WQ6\g01^iS6^!u+[!yT$f@Q2HQ4np+01Of8OA!t,$YQ6[Q!z5%1!{m'AO2!s6$JQ1:f0!wb/!yk%p!|^$6Xf8Q2A!#~a$Q2EQ2AQ2H!#GQ$S6_O6!uv%f:f1g01`9f1Q2H!tQ%f0O5O2i2O2Hr!sy$Oi2P2r!$+v$PS6`O4O4S6aO4O4i2Q3Hms!|Y$Q!|_%i2R4__rc!s4$!%Y=$Qi2S4Hinv!s4$Sf1f0O2n211100001012!#VC%!sF$Li2T3Hf!tJ%T!sSEU2H!t5%U!sRC!zI&!sL&0!sL-12M000i2V1e!u-$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpin!uy%Zi2[4Hsc!#|g$[i2\3Hs!v$%\!#;k6!$LO6Q4mO!$LPA!$Kc-ei2]3H64!s6$]f0O1g01aES6bQ2bO1!$EA,!$Fs,4mQ2nQ!$Fc/6c!#\z'3S6dQ!$E|-!sB,f0Q6bQ3MO1!$Ek/6cO4eQ!$E[$Q!$EV66dO3O4S6eeQ6eQ!$EQ$!$Dr'6cQ3UO3S6f!$D_26fO4S6geQ6gQ!$B3$!#x5$!#wA$5;Q5:Q!#v9+Q!#v474mQ!#v4'S6hO3S6iQ!#v20!#uu1!#u[+Q!#uV%XO1S6jQ5J!#:m&Q5LQ!#bi,!#bY,5PO9S6kQ6fQ4QQ!#a|3!s@$O4S6l!#a|&Q!#aw1!tl%!#aQ/6l!#aQ$Q!#]X<Q5aQ5bQ5cQ6kO1S6m!#\v7Q5eQ5fQ6m!#\b+6nQ!#\H3Q!#\C06k!#A4'!#\%7Q5l!tD&o!#Qr'!#[w$Q5o!s@&!#[rJ5qQ!u206nQ!#['B!tm/!#Zi7!te-!#Zi%6!#ZiK!#ZO0Yp!#ZO-!#Y\:5v!u:5!#XjA!u:/!#XP7!u:-!#XP%6!#XP95zQ6m!#Wx,6nQ!#WUB!tL/!#W;7!tL-!#W;%6!#W;C!#Vy0!vX$!#Vy'!#V'463Q6m!#US,6nQ!#U3?66!u+/!#TA8!u+,!#TA&6!#TA76nQ!#Sy?6:!t:0!#S/7!t:-!#S/%6!#S/A!#Rm0!v>$!#Rm'!#Qw46nQ!#Q`?6A!tr0!#Pn7!tr-!#Pn%6!#Pn=6C!sx0!#O|7!sx-!#O|%6!#O|?!#Ob0!uj$!#Ob'!#No<6G!tX0!#M}46I!tX/!#MM%6!#MM3!#M33XO1S6!~q$!#M3+rf!#>k$!#M-=6MQ6j!t=$!#LA2!#L#0!t$$!#L#7r!#L#/YQ6q!#L#&X!#L#2Y!#L#+q!#L#=X!#L#,X!#L#%qO3!#Dk%6qQ!#K1$Y!#K1,!#Jo0!wS$!%7j'!#Jj4!#JP0!sT$!#JP'!#I]F!sX$!#I]'6]f0Q!#Dq$!#Dj-!#Db-!s+$S!#CYGT!sLH!#DMc!#DH$!#D@$!#D9$!#D2$!#D%$!#Cy$!#CrQ2I!#CrO!s/$]f0O1n10212N12001021112V1112K!tN$N!s+$P!tT7R!tT7!#EH$UQ!$n+<!$m?-ei2^3H1!$@b$^!{7%bQ2^!#EC+eQ28fvQ2fft!$;-/u!#V8;sO3S6t!#Eq,!$f,-6u!#EU01!$dV&6s!$eO'6s!$eO+O3!#Eu+vQ6sQ6uO4eQ!$d]$6tO2!#E{'!sD$!#E[%u!#F~-vO4S6weQ6wQ!$dV-wQ2ffu!uJ0v!uJ<xO3Q6v!#FQ,wQ6xQ!t%%yeQ6yQ!$d,-v!#Q^%zQ1Sfw!su$3Zft!$d$1!sE$!#Z:$fv!tV0w!tV<{!$c}16|eQ6|eQ3^Q6{fvQ3cO3S6}eQ6}!$c:/xO2S6~Q1Wfx!$c:$70!$c:'6~Q70!$J6~!$J6PQ4pQ!$Ot,Q!$Ot'Qp+01M!$GL~!$GLX!vY~!vYTsQ!$K#0Q!vY~!vYf!$K#5Q!$Jz$w!{w0x!{w;71!$Jz$7!$N6$Q72!$Jz/73eQ73eQ4yQ71Q4~O2S74eQ74Q52Q53Q2k!$IY$75eQ75Q1QQ57!#Qg'59O4S76eQ76!#QO46h!#Q-/zQ3[!#Q-1f|!#Q',TO1S77Q!$BW'!$G[,!$GN'!$GF'!$G>'!$G6'!$G-+EQ!$BS2!#Q}I78Q6v!#Q}7!s@$O4S79!#Q};!uc$!$4q,Q!$4l$3[!$4l%!#R>,79!#R>G4vQ5cQ78O1S7:!#R>>7:!#R>+7;!#c3-f}!#`f4!#Fv'f}Q4vQ78!#lZ2f{Q5Af}Q2!%1\0!#7/$4vQ5l!tc&<!#EZ&4vf}Q5o!s=&=O!#RZI4Q!uN0!u12~!u1?~!sd$!u15|Q2>f~!u1954Q!u%,54f~Q!ty:!#r><f}!#g~%!&#04U!s=,!#g{9f~!#gx<!&#2G!vW'2ff~!~Z&5@!~K2>!vr?p+01A!vu>!sF$Q7>!vx7~!up&A!v{97>!v{-7!sP&!v~4!xh'bQ7:!#Tb,!tt+5{Q5h!tk>B!sa$8!#tL6@!tn&B!tn1!#U+'b!xk/!#ZM%!tn2!#X^C!xR$!#X^:!$+1'B!#sH2C!#7A9Q7:!#UY,!u{+64Q5w!u{>EQ5!}m0!#Y8,4!#Y8+!ud-!#Y8%!ud3!tE38Q5|!tE>FQ5z!tE0!#Y1+5!#Y1+!tE-!#Y1%!tE0!#Y/C!w%$!#Y/:!t}0?Q!$0g2Q!#Y&3!t}-!#Y&,!#Uz'6!t}-!#Y&&!t}1!#Xh3!sx/!#Xh+!#Uz':!sx/!#Xh%!sx-!#XfC!uu$!#Xf:!tX+L!z$&J!z$3K!z$<8!#X{6!#VO'A!u,/!#X{%!u,0!s`%!#Xc+!#VO$TO1S7?p!$&''O3S7@!#VO2!s[2!#Y@$77!#Y@2!#|#'!tB1!~@-M!~@&O!~@1>Q!tQ%!s=%!#Vx07@!#Vx/UQ7?!#Vx&T!#Vx2U!#Vx'7?!#Vx=T!#Vx,T!#Vx$7?!#Vx'7?Q!#{t'!#ZX,!#{Z%Q!tq+012Nf1Q2U!#WG-!#[t+?!xx&!#[t+!#WG4J!yN4!#Zt&Q!#zq:Q!#9w<R!#9w@!#X7/!uN-!tH&Q!tH-!#z/-!#y}'PO1O3S7A!tK0!#yt'Q!#yt57BO2S7C!{_$!#yq$7CQ!#yl`O!#yl-K!#yl&7AQ7B!#yl/O!#yl9Q!#yl0MQ6XQ6_O6Q!#xr$!#Z|~!#Z|~!#Z|V!#YN7!#Z|$!#YNK!s/$^!#Z|^!tQ&qQ2>fs!~t10Q2@frO1!s>&!#Bq:r!{x9fs!#BnBei2_3K!$u@%_i2`3K!$uS%`!w:+0!w`9i2a3K2!#z`$a!wg7!sS1b3K2!s3%b!sSEc3K17!s3$c!sSEd3K19!s3$d!sSEe3K18!s3$e!sSEf2K!sR%f!sREg3K3!$XB$g!sSEh3K3!s3%h!sSEi3K2!tU%i!sSEj3K2!tU%j!sSEk3K1!xy%k!sSEl3K1!t$%l!sSEm3K1!s3%m!sSEn2K!tT%n!sR=i2o3HK'!|S$oi2p3Hop!sZ$pi2q3H1!#5#$qi2r2HK!s2$ri2s4regs!s4$si2t2!sY&ti2u1m!s1$uo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_L2 : forall SV m ob idx hold bits regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  let here := code_at s (is_lencode s) idx in
  let op := code_op here in
  getr regs 5 = zw (LC + 4 * idx) -> getr regs 13 = zw op -> getr regs 14 = zw hold -> getr regs 15 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> op < 16 ->
  let idx' := code_val here + hold mod 2 ^ op in
  let here' := code_at s (is_lencode s) idx' in
  idx' < LCN -> code_bits here' <= bits ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x1e4)) : word) m s6u_rom) (mkst R (dl_pc (code_op here')) m s6u_rom)
   /\ KR R /\ getr R 5 = zw (LC + 4 * idx') /\ getr R 13 = zw (code_op here')
   /\ getr R 14 = zw (hold / 2 ^ code_bits here') /\ getr R 15 = zw (bits - code_bits here')
   /\ (forall r, reg_in r [5; 6; 13; 14; 15]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here') /\ 0 <= bits - code_bits here' < 64.
Proof.
  intros SV m ob idx hold bits regs HK HM Hidx here op H5 H13 H14 H15 Hbits Hhold Hop16 idx' here' Hidx' Hcb.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (code_op_range here) as Hop. change (code_op here) with op in Hop.
  pose proof (code_val_range here) as Hval.
  pose proof (Z.mod_pos_bound hold (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  assert (Hidx'0 : 0 <= idx') by (subst idx'; lia).
  pose proof (ctab_read_val s6u_segs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (code_op_range here') as Hop'. pose proof (code_bits_range here') as Hcbr'.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here') = hold / 2 ^ code_bits here') by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here')).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) op) (-1)) = hold mod 2 ^ op).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof (lc_pos_even C) as [HLCp HLCe].
  pose proof HK as HK'. kr_destr HK. clear_layout. clear HM. unfold dl_pc.
  destruct (Z.eqb_spec (code_op here') 0) as [Hz|Hz].
  - symex s6u_segs fastC6 30%nat [false; false; false; true; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(30, EVar 32%nat); (5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
       (8, ELit (-1)); (24, EXor (EVar 32%nat) (ELit (-1))); (17, ELit 31); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [LC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x1e4)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits s6u_segs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op s6u_segs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    all: try rewrite Hmask. all: guards.
    all: match goal with |- @ex _ (fun _ => msteps _ _ _ /\ _) => idtac | |- ?G => idtac "LEFT_L2a" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (5%bv : reg) as A5. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A5, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A13; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex s6u_segs fastC6 30%nat [false; false; false; true; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(30, EVar 32%nat); (5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
       (8, ELit (-1)); (24, EXor (EVar 32%nat) (ELit (-1))); (17, ELit 31); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [LC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x1e4)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits s6u_segs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op s6u_segs m LC LCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    all: try rewrite Hmask. all: guards.
    all: match goal with |- @ex _ (fun _ => msteps _ _ _ /\ _) => idtac | |- ?G => idtac "LEFT_L2b" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (5%bv : reg) as A5. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A5, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A13; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_MSG : forall m A regs,
  getr regs 10 = zw ZP -> getr regs 13 = zw A -> 0 <= A < 2 ^ 63 ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> m x <> None) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x74c)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_inflate_fast + 0x764)) : word) (wbytes m (zw (ZP + 48)) (Z_to_le_bytes 8 A)) s6u_rom)
   /\ getr R 13 = zw BAD /\ (forall r, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2 ()) [] "#%?Pp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ':O1S1;i201xpB1120g002]S1<g003;Q!tD$3gS1=!t;$!t3&>O1S1?Q19O2S1@g00@9S1AQ!t0$@SS1Bf0g00AUS1CQ1?g00B8S1D!sh$>!sh%Eg00BVS1Fg00C2S1GQ1?Q1EO2dO3O2g00CUS1Hp,2ZPO1O3Q!t+$Q1Bf1Q!sz$Q1DQ!tb&=!te+I!s,%JQ1FQ!sx&J!sx$S1KO2Q1Hf2O1O3g00DZS1Lg00E5S1Mg00EQS1Nf!tH%EoS1Of3g011@S1PQ!u/&!t2&Q!tH'!s%/!sB&R!s,%SO1S1TO1S1UO2S1VO2O2!u4$LQ1M!uI$g01RnS1WQ18f0O2S1XO2Q1OQ1Xg00FKS1Y!sM$!tI'!s%+!t/$O1S1Z!s,%[O2O2O2g01aE!vA$;f7f1O1g01>US1\Q1:O1O3O1pB1000!xO+hFg00YjS1]g00[3S1^g00O;S1_f6g00\:S1`f4g00]?S1aQ!x{$UKS1bQ1<!th&bQ1<f5g00UkS1cQ1<!t7$3g00]\S1d!s0$^dS1eg00_hS1fO4S1g!xK&hgS1hQ1_f6Q1gQ1cQ1]O1O4S1ieQ1ig00ioQ1]Q1^Q1_f7Q1`f5Q!tV$Q!tQ46Q!tL-Q1dO3Q1eQ!t=%jO3!t''f0O4Q!tB%7Q1j!tB/keQ1kg00k>S1l!z#,6!z#'EQ1FO3O2S1mQ!zQ0L!sS6J!sS$S1nO2S1oQ1Hf7O1O3S1pg00kYS1qO2f5Q1lQ1pQ1qf4Q1FO4O4!st-mQ1Hg00gAS1rQ1`f6!uq;7!uq>sg00d1S1tg00e:S1uQ!s%~ug00eYS1v!zT%wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO2!x&2oQ1HQ1rQ1sQ1tQ1uQ!sO%HO1S2I!sT'qO2O2S2JeQ2Jeg00l5Q1sf6Q1bg00m>S2K!|2%m^S2LO2S2Mg00ngS2NQ1<Q2LQ1EQ2GO4Q1bQ2MQ!s=,JQ2IO4Q1cQ2M!x6%S2OO3S2PeQ2P!y=$LQ1MQ1N!z6%2S2QQ1O!xt&VO2S2RO2!sK$!sN&f8O2S2SQ1Of8!sH&TO2S2U!u<$Q1lQ2QQ2Rg010XS2VQ1QQ1UO2S2WQ1OQ1NQ1QO2S2X!st%!sB$!s?'VO2!#3N$S2Y!s/'Z!sN'!s\$[Q1qg011]S2\!t$%f1O3pB0000i212HapB0121S2]Q!sS$!sd'!t%+pB1!sF$^g00oGS2_p,1SQ1DQ1!y'$`O2S2a!v0'1SO2!sh&!s@%b!s4%g0108S2c!sb$2`O2!t+-!u+$dQ!up&DQ1!y~$eO2S2fQ!um+2e!um,PQ1Q!s7$S2g!ux,h!s/'i!u@&!uh%2e!uh,!ub'j!ub0!sk,!ub'k!t\-!{W$lO2S2m!t\-l!t\3!sH$n!t\,o!s/'p!t\1l!t\5q!t\1n!t\3r!t\-SO1S2sO2S2t!t\-s!t\3!sH$u!t\,v!s/'w!t\1s!t\5x!t\1u!t\3y!t\%g008<S2zp,1sO1O2S2{!t_-!s=+!te1!sT-|!tk,}!s/'~!tk1!sT&!tq430!tq1|!tq231!tq+6`S32!tC+33!tq,!s=,!tq0!sT/4!tq+35!s/'6!tq0!sT'!tq57!tq0!sq,!tq'8Q2_!#3:$!|6$39!~c$!|<&Q2c!sB,!|823:!uS'12AS3;!t},<!uS-;!uS9!sT-=!uS,>!s/'?!uS1;!uS;@!uS1=!uS3Af1g013ZS3Bg0144g014ZQ!#4B%O2Q2XeS3CO1S3DQ3>f5Q!s3%EQ35f8!s3&FQ2}f;!s3&GQ2vf>!s3&HQ2ofA!s3&IQ2hfE!s3&JQ2YQ1<Q1cg015;S3KO1g015gS3LQ!s3&6GS3MQ1<f!u|$Ng016eS3OQ1<!sE$7CS3Pg017gS3Q!s;'8RS3Rg0191S3SQ3Sg019QS3Tg01:US3UQ!sQ&Q3RQ!sG$Q!sB$;9S3VQ1<g01;dS3W!ti$NO2S3Xg01B6S3Yg01<nS3Z!sA$3O2S3[O4g01=QS3\O7S3]Q1\Q3SO1Q!t59Q!t0$Q!sx$<GS3^Q3[O4Q!sc%_O8g01?7!s_,TO2S3`g01?Yf0f2Q3Bg00ScS3ag01@KS3bO2S3cQ1AQ!s9%kf0f2O2Q3bO3dg01A!u<&f1O3O4S3di224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!ya$5!sr$OQ1Nf0O2S3e!yh%!wa%f!yj-5f0!{w$p,4HZP!sR$gi267__arith!t%$6i277__sat80!s7$7i28!s7%77!s7$8i29!s7&5!s7$9i2:!s7&3!s7$:i2;!s7&1!s7$;i2<!s7%69!s7$<i2=!s7&6!s7$=i2>!s7&!s{%>!s='?!s=&!tK%?i2@!s7&8!s7$@!sv'A!t@&!u+%A!tF'B!s=&2!s7$B!tn'C!s=&4!s7$C!u>'D!s=&!tc%D!s+$8i2E!s=&!tA%Ei2F!s7&!uD%F!s+$7Q2WQ2ZQ2]Q2^Q2aQ2dQ2fQ2iQ2jQ2kQ2mQ2pQ2qQ2rQ2tQ2wQ2xQ2yQ2{Q2~Q30Q31Q33Q36Q37Q38Q39Q3:Q3<Q3?Q3@Q3AQ!~F$Q!~?$Q!~8$Q!~1$Q!~&$Q!}{$Q!}t-!}b$Q!}j&Q3NQ!}V&Q3P!{j9!|%>g01a^S3h!|4$[Q!}<&[O2O3S3iQ!}9$bAS3j!sG$!sD%QO2S3kQ11Q1TO1O3S3l!|b+m!}GJ[Q3YQ!s^-nO8Q3`Q3d!w9$!xC%!z3%4!{r1Yf0!tn$!#DY$3oQ1Of1!s3&p!{z<!|A$q!sv$!xq%!{Y&!y6%!yS%!s+$;!s+$<!s+$=!s+$>!s2-?!s+$@!sJ-A!s\-B!sn-C!t$-!z,&!s+$E!s+$!yo&O4Q1lQ2UQ1q!s/$SQ2T!z'~!z'Rp-0!z-Xg01:1S3r!xm9_g01>1!sB7f3O6S3sO7!yY,_!y+Ci2G4__p!#6-$G!u$'!#Jx&0O2f1O2Q!#6'0!s+$Gf0Q1Of!#KZ$fPfLO!s~%!y4~!y4S!xx~!xx~!xx/Q!xs;sQ3n!xV/!~\D!xN2f1Q1Of0Q!#]A%!~W1!xN,!xs$P!xN~!xN`O!#YA/!zr&g01B]S3tQ1`f7!#Y>:8!#Y><3uQ2FO2S3v!#F[$3v!vC'!t3-Q3tQ3uQ2HO2S3w!sO&w!sO+!#V;$3xeQ3xeg01CbQ3uQ1bQ2Kg01DlS3yQ1<O2S3zQ2NQ!s4$Q2FQ1V!#V/$!s=0H!s=&cQ3zO1S3{O3O3S3|O2S3}eQ3}Q1FQ1qeQ1qeg01EKQ1`f8!up;9!up<Q3{O2S3~eQ3~Q1lg01bdS40Q1_f;Q1`f9!sy;:!vk=41Q2Ng01G_S42!#Cx$cmQ2G!#cm0I!#cj$O1S43!s@$ZO1S44O3S45g00VKS46O4S47O4S48Q1LQ!te'!t-$Q!t%$Q45Q3bO4S49O4S4:!#XK'!ww%!#e6&43O2S4;O2S4<!sA$!s>'4O2Q2nO2S4=!#@=~!#@=~!#@='!#IKKQ3^Q!#@I1!v?%>O3S4?!#?C&4@!#?CF!#H,&Q1Yf1!sn&A!#Ny/5Q3g!s\$!#3K~!#3KQS4B!x^~!x^~!x^-!#DbJ!xX24O2S4CO3!xt$!#Ev$kQ18O3S4D!xi+E!xiHo!|Z%f1!|W,!xf1!#Di~!#Di[!#7t&1YQ1rQ41Q2GO2S4F!z{&G!#bJ%YQ4F!uN,O2S4Heg01e4S4IQ41Q45O2eQ3ap-0g01f:S4J!#4B&7O3g01fWS4K!#4`&g01g\S4L!sI-S4MO4Q!ss&MO2n010!s#$20101eQ48eQ1lQ4:!#Ff%1LQ4<Q4=!#:3%MQ43!x<&N!#S`'h9S4O!#7c%HQ4;O1S4PQ1}O4Q3bO3S4QO2!{_~!{_~!{_9!#5aD!#B%84@Q4EO7O8!{NKO!#V@%!yU/f2!yI$!yF'f2!yE/!#_E-!#Mp6!#Vs&!#Gf~!#GfX1lQ4NQ4Q!y>~!y>T!y;1g01i9S4R!xF&!yE'!#5\>4>Q3^Q4C!#58%!xc;Q4Nf!#Y$$!wX~!wXSg01iW!#3O%;Q1}Q!#:[~!#:[~!#:[Z4?!#:[%2`O2S4SO3S4T!x>$!#:P&!#:MNQ4A!so$!#:N~!#:Njg01jgg01kRS4UQ1uQ1vO1Q1}!#3z%DQ13O1!v5&Vg01klS4W!#Jb%4Ug01lQS4XQ1Mg01m1!sg,!s_&3B!x,$!s4%O2Q1}Q2`!s<&!s{%YO<!~f~!~fbQ!~aP!#_m%!uc+3^Q4S!~nDV!~n~!~nZO4!$3+'!~o$!$2s'!{C$;Q4XQ1}O1S4ZO2S4[O2O2f7f1g01mS!s]-WQ18f1O2S4\O2S4]Q1OQ4\Q4[O2S4^!#;1$!s<+!t$%!#s@$O2S4_g01n:Q4]Q4^!sL31<f!#r3$0Q2`O1S4!y`$aO2g01ncS4bQ4]O1Q4!wV%!#b~$!sY,!s4$!z~$bQ1Of1f0O2O1i2H1y!sH$H!sN&4\Q4\!zj&4\O2Q4[Q4ag01oA!s~'!s%/Y!t20!s19!#4{$<!s{%g01og!s7%g020JQ1Y!t[&4O2i2I1m!s]$Ii2J1n!s1$J!wC$;!tb';O2Q4ZQ4`g020n!}K&!uQ&X!wk$!tT83y!sg'Xf0O1O2!sI'!}R$4YO<OBO<O6f0O4Q4_!#8X~!#8XU!#8[3g021S!vs$MQ1<f2O2f!}n+O4!#^HZ!#>%??Q3^Q!#uT%!$=#%2S4c!~I+!sc@cQ3YQ4T!#9N&7!#DxB!#kvC^Q!tIP3i!tI+!#fDDK4__x!y7%K!wE'!#Ev$Yf0!#L>%d!#F5$Of1!}U$d!}{+!sQ%f1f!s2$Of2!#O1$!$>k&!#aR3Kf0!#3;%JO2p,2ZPfH!#F=~!#F=Xi2L3Hx!#7Z$LO2i2M2Hx!v@$M!|W%O8!#as&4H!s+$!#MT%Q!#MO-G!zw$2!s'$QQ44!#I_$1!#M]%O2O2eQ!#OC+Q45O4!#Or%Q!#Om+9O3!sK0L!s?-S4e!#Oc+e!#Oc5:e!#cm%g01FU!sk+1bQ2K!sn%O2S4fQ47Q1bQ4fQ49Q1cQ4f!$8m%4gO4S4heQ4hg01Hfp,2fxQ1_g01J3S4iQ20g022nS4jg01K=S4kQ2OQ3|Q4gf:!#`~4;!#`~-S4lQ1d!#a#$!#`d,=!s/-!s22!s%/4!#a0&!s$/S4m!s51nQ1CQ18Q4n!$Hu&8Q4n!$Hu$4of<g00QJS4pg01LFg00f8S4q!t[1!s%$!s~3rO1S4s!vg$LQ1t!#AG%!s4+!#AX$!s90w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4+2G!s=,2!tU022!s4+!u^&=!#d|,=!s+-TO!v|6t!sr04!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40A!s40B!s40C!s40D!s40EO1Q1cQ2L!z|%!s$_S4uQ1bg01MPS4vg0246Q2GQ43Q1}!$C&'4vO1O3S4wQ1uQ2H!tZ%!#ld2!$Nq1!s%~!s%g7!yj5!s$~!s$$S4xO1S4y!#p+7!s=71v!vt&4x!sf%z!sJ6!#Lp%!sB8w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=820!s=9!u\922!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!#xV$!s$cQ1bQ42Q45!s/-cQ42!#4d${!$X\$!#?M$42O2O1Q4{!s9&!s%&LQ1<O2Q3yO2Q2LO2O1O9S4|Q!$X}%Q3B!#{<$NWS4}Q3L!$Y;$2S4~Q2NQ!s9,Q!sZ,O4S50O2Q1AQ4~g01OaQ1_Q4iQ20Q3bQ4jQ4kg01PcQ4n!#@8$g01R0Q1<Q4lO2Q4gO5!sr+8Q50O3dQ3cg01RPS51Q10f0O!s,$1O1Q!$U/%0f2O1f1f0O!$aq$<Q1Wf3!#G8$Wf3f1O2O3S5!#G3%!sI,!$/G$!s/$0O2!sc&0f3O1!sA$3!$F:%53Q52!sB&4O1!t$$!sB&g01SXf2!tJ%f0n20!#D0&12!s-%0i2N2b!#IT$Ni2O2b!$0~$O!#P{$S54Q!uM453pB112N!s+$O!s+$JS55f0Q18!#B--O3S56Q1HQ4nO1S57!#Q%&n!wG%!u[$Q18Q56!u]$!s1$7O2O3dO4i2P1HpB212Pf4f3!u:&Lg00M]S58Q1@!s%$Lg01T<S59Q1`f;!$#,:<Q!$#,;5:g01UBQ4|O1S5;!wj%LQ10Q1?O1S5<!#o\&0TCS5=f0g01VGg01WPQ2Og01XYO2Q5;O2O2Q46O3S5>!$_p+!x0$S5?Q1Bf=!xV%!w_%i2Q1r!vX$Q!u;%Y]S5@Q1_f=Q5:Q4|O4g00N7S5AQ1_g00PHS5Bp,2fxf;Q4of=Q4pO5Q!s:'0!$\#%!uE$Zb!uE&CO2O1g01[eS5DQ5:f=g01\m!sD&EO3!sk$!#K1$O2i2R1R!xe$RO2Q!w&-Q!v}%<!v};=!v}>FQ!vs,5<Q!v;+!v2%>!v2/!v,+Q!v$%>Q5F!v$$Q!u{$!ub+<Q56f>!uv:FQ!ul%Q5DQ5Ff>Q!u]4!uX%!uV1!t-0=Q56f?!t-4!{>%r!{>&Gg025=S5Hf?Q4Pg026@S5IQ1}f>!}a$!t@%!~`'!x{$0Q1!{`$Hg027=S5JO1O3S5KQ!y{'Q5=f0Q1b!s7$nQ1cQ5!vs$S5L!ys+M!v^0?!v^5!uY,O2f0!x/0>!x/;?!x/>N!x/@@!x/?@Q5N!x/7>Q56f@!x/:N!x//Nf@!x/5!uG,?!uG;@!uG>OQ5;f1!uG51B!#71$Q1BfA!uM?AQ5O!uM7?Q56fA!uM11!uM'O!uM/OfA!uM3!zN>AQ56fC!vM35GQ5HfCQ4PQ!z6%B!z62!yo%!yG2C!#4?$P!yJ@!v{%A!v{;B!v{<Q5;f3!vx86!vx'D!vx?DQ1`fB!tF;C!xC>Q!wW7BQ56fD!vW14!wW'Q!wW/QfD!wW4!u;57!u;'E!u;?EQ1`fC!u;;D!u;>R!u;7CQ56fE!u;15!u;'R!u;/RfE!u;1!yj>EQ56fG!yj9G!yj,F!yjGG!yj%S!yjA!vi19!vi$!sZ3!vc,HQ1`fF!vc;G!vc>T!vc7FQ56fH!ue18!vc'T!vc/TfH!vc2!tb+IQ1`fG!tb;H!tb>U!tb7GQ56fI!tb19!tb'U!tb/UfI!tb/!xE>IQ56fK!xE9K!xE,J!xEGK!#9RC!v5%KQ1`fI!v5;J!#33<!v26JQ56fL!u61<!$uj&`fJ!t4;K!wC>V!vi/VfL!vi1!tM0KQ56fM!sB$S5W!s=+=Q1HQ4rO1S5XQ5HfM!vh,L!vh-S5Y!#pn'!s~&!sj2!u<%K!u<;L!u<>ZQ4s!u<+ZfMQ4w!u<;LQ56fN!vc1>Q!u1%N!u1,M!u1-!xS%ef0O1Q5YQ54Q!#IE&5GQ5X!#I/&r!#I/2G!#I/+X!#I/%!#I&$!~H'!#Ak+!#e3&rO2dO3Q5XO3g01^1!z/$X!s+$!u<0NQ56fP!wR&[!s=+@f0Q5HfP!u>,OO2O3S5\!uA&i2S1b!wL$Sf1Q5Gf0O6!t%2MQ56fO!v?1?!|4&O!t#,N!v?-g01^O!}+;OQ56fQ!}+9Q!sv,P!}+GQ!#6K$]!}/;f@Q1l!tN'!v5-!t=$\!t+-!#6i'@!#EM&Q!#EH$!tC01BfB!#:t&P!~O7f0g028R!sr,KQ5<eS5^O2S5_!{;,N!{;;O!{;<g0290Q4uQ5^O!#UW$1HQ4tO1S5`f<Q5^!$+j%9Q5`O2O6!vF'_Q5`O3Q!%/E-A!uZ?5PQ!vn3!#:/%Mf;f1g01`9f1Q5LQ5LQ3cf0O5O2i2T2Hr!w:$Ti2U2r!~8%UO4i2V3A1!#tA$VO4O4i2W3Hms!s7$W!{e%i2X4__rc!s4$X!s`$Wi2Y4Hinv!s4$!#}|%n211100001012!s/$0!t6%Pi2Z3Hf!tO%Z!sSE[2H!#Ny$[!sRC!y]&!sL&0!sL-!#Ui$i2\1e!u-$\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!uy%`i2a4Hsc!#ut$ai2b3Hs!v$%bi2c2WZ!tQ$ci2d2HA!s2$di2e3H13!s3$ei2f3H1!t}%fi2g4regs!s4$gi2h1!sY%h!s+$Io").
Qed.

Lemma blk_MODE : forall m md regs,
  getr regs 11 = zw S -> getr regs 13 = zw md -> 0 <= md < 2 ^ 31 ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> m x <> None) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x764)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_inflate_fast + 0x768)) : word) (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 md)) s6u_rom)
   /\ (forall r, getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2 ()) [] "#%:Pp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ':O1S1;i201xpB1120g002]S1<g003;Q!tD$3gS1=!t;$!t3&>O1S1?Q19O2S1@g00@9S1AQ!t0$@SS1Bf0g00AUS1CQ1?g00B8S1DQ1=Q1>!sh%Eg00BVS1Fg00C2S1GQ1?Q1EO2dO3O2g00CUS1Hp,1SO1O3Q!t'$Q1Bf1Q!sy$Q!st&2!s+$!td&I!s,%JQ1FQ!sw&J!sw&Q1Hf2O1O3g00DZS1Kg00E5S1Lg00EQS1Mf!tD%EoS1Nf3g011@S1O!t5$!um,P!tE'!s%+!s?&Q!s,%RO1S1SO2S1TO2O2!u%$KQ1Lp,1Sg01RnS1UQ18f0O2S1VO2Q1NQ1Vg00FKS1Wp,1S!t?'2!uQ'!x[3Q!t:%!s$5S1XO2O2O2g01aE!vO$;f7f1O1g01>US1YQ1:O1O3O1pB1000!x\+hFg00YjS1Zg00[3S1[g00O;S1\f6g00\:S1]f4g00]?S1^Q!y0$UKS1_Q1<!u&%_Q1<f5g00UkS1`Q1<!t6$3g00]\S1a!s0$^dS1bg00_hS1cO4S1!xW'hgS1eQ1\f6Q1dQ1`Q1ZO1O4S1feQ1fg00ioQ1ZQ1[Q1\f7Q1]f5Q!tU$Q!tP36Q!tK-Q1aO3Q1bQ!t<%gO3!t&'f0O4Q!tA%7Q1g!tA/heQ1hg00k>S1i!z3,6!z3'EQ1FO3O2S1jQ!z\/K!sR6J!sR+kQ1Hf7O1O3S1lg00kYS1mO2f5Q1iQ1lQ1mf4Q1FO4O4!sq-jQ1Hg00gAS1nQ1]f6!ul:7!ul>og00d1S1pg00e:S1qQ!s%~qg00eYS1r!zM%sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2CO2!w~2kQ1HQ1nQ1oQ1pQ1qQ!sO%DO1S2E!sT'mO2O2S2FeQ2Feg00l5Q1of6Q1_g00m>S2G!|'%m^S2HO2S2Ig00ngS2JQ1<Q2HQ1EQ2CO4Q1_Q2IQ!s=,JQ2EO4Q1`Q2I!x6%S2KO3S2LeQ2L!y<$KQ1LQ1M!z1$2S2MQ1N!xr%OQ!#4E+RO1S2NO1S2OO2S2PO2S2QO2!sd$!sg&f8O2S2RQ1Nf8Q1TO2S2!sw$T!uU$Q1iQ2MQ2Qg00oGS2U!#4B'!w?$VO2S2WQ2M!sr%Q!s7%X!s4%g0108S2Y!sY$2VO2O2!#3o'000S2Zg010XS2[Q1PQ!tp%\Q1NQ1MQ1!ty$]!s}'O!#5q%MQ2P!sl'S2^!s/'_!sN&!s\%`Q1mg011]S2a!t$%f1O3pB0000i212HapB0121S2bQ!sS$!t4'P!to-!sF$cQ!tj%1DQ1!yz$dO2S2eQ!tg,d!tg+!w>%!sH%f!tr,g!s/'h!t:&!tb&d!tb,!t\'i!t\1f!t\3j!t\'!wf$k!tT,1S!tT,T!tI,l!s/'m!tI01S!tI5n!tI0!sk,!tI'o!v#-!|v$pO2S2q!v#-p!v#3!sH$r!t\,s!s/'t!v#1p!t\5u!v#1r!t\3v!t\%g008<S2wp,1sO1O2S2x!t_-!s=+!te1!sT-y!tk,z!s/'{!tk1!sT&!tq5|!tq1y!tq3}!tq+6`S2~!tC+30!tq-~!tq9!sT-1!tq+3!s/+3!tq1~!tq:34!tq0!sq,!tq&35Q2Up,2ZP!}l%36!sP%!s9$O2Q!}|'Q2Y!sL,!}x237!u]'12AS38!u/,9!u],!s=,!u]0!sT/:!u],;!s/'<!u]0!sT'!u]5=!u]1:!u]3>f1g013ZS3?g0144g014ZQ!#33%O2Q2]eS3@O1S3AQ3;f5Q!s3%BQ32f8!s3&CQ2zf;!s3&DQ2sf>!s3&EQ2lfA!s3&FQ2gfD!s3&GQ2!#=4$`g015;S3HO1g015gS3IQ!s3&6GS3JQ1<f!u|$Kg016eS3LQ1<!sE$7CS3Mg017gS3N!s;'8RS3Og0191S3PQ3Pg019QS3Qg01:US3RQ!sQ&Q3OQ!sG$Q!sB$;9S3SQ1<g01;dS3T!ti$MO2S3Ug01B6S3Vg01<nS3W!sA$3O2S3XO4g01=QS3YO7S3ZQ1YQ3PO1Q!t59Q!t0$Q!sx$<GS3[Q3XO4Q!sc%\O8g01?7!s_,QO2S3]g01?Yf0f2Q3?g00ScS3^g01@KS3_O2S3`Q1AQ!s9%kf0f2O2Q3_O3dg01A!ty%Mf1O3O4S3ai224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!ya$5!sr$NQ1Mf0O2S3b!yh%!wa%c!yj-5f0p,1Sp,3HS!sP$di267__arith!t#$6i277__sat79!s7$7i28!s7&7!s7$8i29!s7&5!s7$9i2:!s7&3!s7$:i2;!s7&1!s7$;i2<!s7%6!s{%<i2=!s7&6!s7$=i2>!s7&!s{%>!s='?!s=&!tK%?i2@!s7&8!s7$@!sv'A!t@&0!s7$A!tF'B!s=&2!s7$B!tn'C!s=&4!s7$C!u>'D!s=&!tc%D!s+$8i2E!s=&!tA%E!s+$7i2F!s=%8!tA%FQ2\Q2_Q2bQ2cQ2WQ2ZQ2eQ2hQ2iQ2jQ2kQ2mQ2nQ2oQ2qQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q30Q33Q34Q35Q36Q37Q39Q3<Q3=Q3>Q!~D$Q!~=$Q!~6$Q!~/$Q!~$$Q!}y%E!}y$!}v+!}d$Q!}l&Q3KQ!}X&Q3M!{l9!|'>g01a^S3e!|6$XQ!}>&XO2O3S3fQ!};$bAS3g!sG$!sD%PO2S3hQ11Q2NO1O3S3i!|d+j!}IJXQ3VQ!s^+O8Q3]Q3a!w:$!xD%!z4%4!{q1Wf0!tk$Q2!tR$kQ1Nf1!#A^2!{v/!|;$l!sq$!xm%F!xm%!y2%!yO%!s+$;!s+$<!s+$=!s+$>!s2-?!s+$@!sJ-A!s\-B!sn-C!t$-!z%&!s+$!yv&!s+$FO4Q1iQ2TQ1m!s/$RQ2S!ys'!z,/!z#~!z#8Q3GQ2^p-0!y~Xg01:1S3m!xe9\g01>1!sB7f3O6S3nO7!yQ,\!y#Ci2G4__p!#6$$G!u$'!#J`&0O2f1O2Q!#5}0!s+$Gf0Q1NfPQ1TO2fPfLO!s~%6!wf-!y4~!y4G!xx~!xx~!xx/Q!xs;n!~tH!#3r$hQ11Q1RO1O3!#3d'o!y;/o!y;C!y32f1Q1Nf0Q!#^9&Nf1!#Jx2!y:-!y_$P!y:~!y:`O!#Z,/!{^&g01B]S3pQ1]f7!#Z&98!#Z&<3qQ2BO2S3r!#G@$3rQ2!#Ei$!t2-Q3pQ3qQ2DO2S3s!sO&s!vr+!#W#$3teQ3teg01CbQ3qQ1_Q2Gg01DlS3uQ1<O2S3vQ2JQ!s4$Q2BQ2P!#Vs$!s=0DQ1T!#Vs$3vO1S3wO3O3S3xO2S3yeQ3yQ1FQ1meQ1meg01EKQ1]f8!uo:9!uo<Q3wO2S3zeQ3zQ1ig01bdS3{Q1\f;Q1]f9!sx::!vi>|Q2Jg01G_S3}!#D[$cmQ2CQ2V!#dn&!#g1$3~O3S40g00VKS41O4S42O4S43Q1KQ!tR'!st$Q!so$Q40Q3_O4S44O4S45!#Xb'!#S/%W!#X&'S46O2S47!s@$!s=%3~O2Q2rO2S48!#3k~!#3kP!#3hY!#IrKQ3[Q!#@n1!v>%9O3S4:!#3b&4;!#?kF!#HT&Q1Wf1!sn&<!#3I0Q3d!s\$!#34~!#34QS4=!x^C!xR/!xj/!x^bl!x^$s!x^f!#E/J!xX13~O2S4>O3!xt$!#9O'8O3S4?!xi+@!xiHk!|Y%f1!|W,!xf1!#E>-!#8t~!#8tO!#7^&1WQ1nQ3|Q2CO2S4A!z{&BO2!uM%Q4A!uN,O2S4Ceg01e4S4DQ3|Q40O2eQ3^p-0g01f:S4E!#4@&2O3g01fWS4F!#4^&g01g\S4G!sI-S4HO4Q!ss&HO2n010!s#$20101eQ43eQ1iQ45!#G;%1KQ47Q48!#9u%LQ2V!x<&I!#T/'h9S4J!#7N%HQ46O1S4KQ1uO4Q3_O3S4LO2!{_~!{_~!{_9!#5aD!#BV84;Q4@O7O8!{NKN!#Vg%!yU/f2!#_X%!{m&2!yE/!#_l-!#NC4!#WA%!#H8~!#H8X1iQ4IQ4L!#;T~!#;TR!y81g01i9S4M!xC&!yB'!#5Y>49Q3[Q4>!#55%!x`;Q4If!#X3$!wX~!wXSg01iW!~0%46Q1uQ!#:X~!#:X~!#:XZ4:!#Y\&DQ14O1S4NO2S4OO3S4P!xF$?!#Y&M!#:R&Q4<Q4N!#:S~!#:Slg01jgg01kRS4QQ1qQ1rO1Q1u!#4#%DQ13O1!uD$S4Rg01klS4S!#JQ%4Qg01lQS4TQ1Lg01m1!sg,!s_&3?!v|'3!#lq$uQ4N!s<&!s{%UO<!~n~!~nbQ!~iP!ya,!uc%3[Q4O!~vDR!~v~!~vZO4!$3q'!~w$!$3a'!{C$6Q4TQ1uO1S4VO2S4WO2O2f7f1g01mS!s]-UQ18f1O2S4XO2S4YQ1NQ4XQ4WO2S4Z!#;6$!s<+!t$&N!$3{$S4[g01n:Q4YQ4Z!sL31<f!#r_$0Q4NO1S4\O2S4]O2g01ncS4^Q4YO1Q4!w\$!#cS%!sY,!s4$!z?$^Q1Nf1f0O2O1i2H1y!sH$H!t%'XQ4X!zj'XO2Q4WQ4]g01oA!s~'!s%/W!t20!s19!#np$<!s{%g01og!s7%g020JQ1W!t[&4O2i2I1m!s]$Ii2J1n!s1$J!vA$6!tb'6O2Q4VQ4\g020n!}K&!uQ&T!wk$!tT83u!sg'Tf0O1O2!sI'!}R$4UO<OBO<O6f0O4Q4[!#Qr~!#QrU!#8c3g021!}5%JQ1<f2O2f!}n+O4!#^zZ!#>1?:Q3[Q!#v$%!$=d%2S4_!~I+!sc@_Q3VQ4P!#9N&7!#D}B!#`RC[Q!tIP3f!tI+!#fvDK4__x!y7%K!wE'!#E{$Wf0!#LC%`!#F:$Nf1!}U$`!}{+!sQ%f1f!#a7%2!#O6$!$??&!#a@3Kf0!#3;%JO2p,1SfH!#FD~!#FDXi2L3Hx!#7Y$LO2i2M2Hx!v?$M!|V%O8!#a`&4C!s+$!#MX%Q!#MS-B!zv$2!s'$QQ3~!#Ic$1!#Ma%O2O2eQ!#OG+Q40O4!#Ov%Q!#Oq+4O3!sK0G!s?-S4a!#Og+a!#Og55e!#cZ%g01FU!sk+1_Q2!sn&O2S4bQ42Q1_Q4bQ44Q1`Q4b!$9G%4cO4S4deQ4dg01Hfp,2fxQ1\g01J3S4eQ1{g022nS4fg01K=S4gQ2KQ3xQ4cf:!#`m3;!#`m-S4hQ1a!#`n$!$F@,=!s%1!s;8=Q14!$FG14i!$F\54jQ1CQ18Q4j!$IU&8Q4jO2dO3S4kf<g00QJS4lg01LFg00f8!$Gr0!s%/=Q!t29mO1S4n!vr$HQ1p!#AQ%!s4+!#Ab$!s90s!s40t!s40u!s40v!s40w!s40x!s40y!s40z!s40{!s4+2C!s=-}!s=,E!s=,20!sb/2!u0022!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40AO1Q1`Q2H!zS%!s$_Q1_g01MPS4og0246!#hk&u!$C/'4oO1O3S4!$D[$D!tW%!#k}1!z><!s%~!s%^7!{y5!s$CS4q!sKE!s$AS4rO1!#oE8DQ!t,$!sB41r!vy&!sa$1S4s!sJ6!#LG%!sB8s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=820!s=9!v`922!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=%!#wt$!s$c!t+$}Q40!s/-`Q3}!#4i$t!$Xa$!#>}%}O2O1Q4t!s9&!s%&HQ1<O2Q3uO2Q2HO2O1O9S4uQ!$Y&%Q3?!#zZ$NWS4vQ3I!$Y@$2S4wQ2JQ!s9,Q!sZ,O4S4xO2Q1AQ4wg01OaQ1\Q4eQ1{Q3_Q4fQ4gg01PcQ4j!#?h$g01R0Q1<Q4hO2Q4cO5!sr+8Q4xO3dQ3`g01RPS4yQ10f0O1Q10f1O1Q!$U9%0f2O1f1f0O!$b&$<Q1Uf3!#Fg$Uf3f1O2O3S4!$J7%!sI,!$/P$!s/$0O2!sc&0f3O1!sA$3!$F=%4{Q4z!sB&4O1!t$$!sB&g01SXf2!tJ%f0n20!#C`&12!s-%0i2N2b!#I'$Ni2O2b!$1/$O!#PR$S4|Q!uM44{pB112N!s+$O!s+$JS4}f0Q18!#A_-O3S4~Q1HQ4jO1S50!#PX&j!wG%!u[$!sS$~!u]$Q18Q5!u_$dO4i2P1HpB212Pf4f3!u:&Lg00M]S51Q1@!s%$Kg01T<S52Q1]f;!#~L9<Q!#~L;53g01UBQ4uO1S54!wi%KQ10Q1?O1S55!#o7&0TCf0g01VGg01WPQ2Kg01XYO2Q54O2O2Q41O3S56!$_r+!x+$S57Q1Bf=!xR%!w[%i2Q1r!vT$Q!u7%Y]S58Q1\f=Q53Q4uO4g00N7S59Q1\g00PHS5:p,2fxf;Q4kf=Q4lO5Q!s:'0!$\,%!uB$Zb!uB&;O2O1g01[eS5<Q53f=g01\m!sD&=O3!sk$!#J]$O2i2R1R!xa$RO2Q!v~-Q!vy%<!vy:=!vy>>Q!vo,55Q!v:+!v1%>!v1/!v++Q!v#%>Q5>!v#$Q!uz$!ua+<Q4~f>!uu:>Q!uk%Q5<Q5>f>Q!u\4!uW%!uU1!t-0=Q4~f?!t-4!{9%m!{9%5?g025=S5@f?Q4Kg026@S5AQ1uf>!}\$!t@%Q!yR%!$mO%f0O2S5B!uo%0!uo&12Q!tb'O2f0!w70>!w7:?!w7>C!w7@@!w7?@Q5C!w77>Q4~f@!w7:C!w7/Cf@!w75!uF,?!uF:@!uF>DQ54f1!uF51B!#63$Q1BfA!uL?AQ5D!uL7?Q4~fA!uL11!uL'D!uL/DfA!uL3!yU>AQ4~fC!vL35?Q5@fCQ4KQ!y=%B!y=8!y4%B!y4<!vf%A!vf:B!vf<Q54f3!vc86!vc'D!vc?DQ1]fB!tE:C!x,>E!wA7BQ4~fD!vA14!wA'E!wA/EfD!wA4!u:57!u:'E!u:?EQ1]fC!u::D!u:>F!u:7CQ4~fE!u:15!u:'F!u:/FfE!u:1!yS>EQ4~fG!yS9G!yS,F!yS>F!yS=!vT19!vT'G!vT?HQ1]fF!vT:G!vT>G!vT7FQ4~fH!uV18!vT'G!vT/GfH!vT2!ta+IQ1]fG!ta:H!ta>H!ta7GQ4~fI!ta19!ta'H!ta/HfI!ta/!x5>IQ4~fK!x59K!x5,J!x5>J!x5=!u{$KQ1]fI!u{:J!~g=!ux6JQ4~fL!t|1<!$t=&]fJ!t3:K!w0>I!vV/IfL!vV1!tL0KQ4~fM!sB$S5J!s=+=Q1HQ4mO1S5KQ5@fM!vU,L!vU-S5L!#ne'!s~&!sj2!u;%K!u;:L!u;>MQ4n!u;+MfMQ4p!u;;LQ4~fN!va1>Q!u0%N!u0,M!u0-!|}%ef0O1Q5LQ4|Q!#Gd&5?Q5K!#GN&m!#GN15?!#GN+KO!#GN$!#GI$!~8'!#@7+!#c'&mO2dO3Q5KO3g01^1!y|$K!s+$!u<0NQ4~fP!wQ&N!s=+@f0Q5@fP!u>,OO2O3S5O!uA&i2S1b!wK$Sf1Q5?f0O6!t%2MQ4~fO!v?1?!{x&O!t#,N!v?-g01^O!|p;OQ4~fQ!|p9Q!sv,P!|p>P!|p7f@Q1i!t:'!uy-!t%$O!sp41BfAf0!#6E$O!sv/f0Q55f9f0Q3?Q3^Q41!#H0$T2r!zm%TO4O4i2U3Hms!x-$U!x4%i2V4__rc!s4$V!sQ$Ui2W4Hinv!s4$!#xA%n211100001012!#O6%!sF$Pi2X3Hfr!s3$X!sSEY2H!#Ik$Y!sRC!v@&!sL&0!sL-!#PW$i2Z1e!u-$Zi2[4Hsok!s4$[i2\3Hfb!s3$\i2]3Hv!s3%]i2^5Hpin!uy%^i2_4Hsc!#p:$_i2`3Hs!v$%`i2a2WS!tQ$ai2b3Hmd!s3$bi2c3H13!s3$ci2d3H1!#Qt$di2e4regs!s4$ei2f2!sZ&f!s+$Io").
Qed.

(* [comment removed for export] *)
Lemma brk_msg : forall SV m ob a regs,
  getr regs 10 = zw ZP -> getr regs 11 = zw S -> MEMI SV m ob -> getr regs 13 = zw (msg6_addr a) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x74c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x768)) : word) (brk_mem m ZP S BAD (Some a)) s6u_rom)
   /\ (forall r, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2 ()) [] "#'i+p%1p%2p%3p%4p%5p'2g015gS10g00m>S11Q11g002]S12g01DlO2Q12O2O1g0000S13g000SS14g0011S15Q!s%1g001VS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g002;Q13Q14Q18!sY%>O1S1?pB1000g02:5Q12g003;Q!tB$3gS1@!t9$!t1&AO1S1BQ1=O2S1Cg00@9S1DQ!t'$@SS1Ef0g00AUS1FQ1Bg00B8S1G!sh$A!sh%Hg00BVS1Ig00C2S1JQ1BQ1HO2dO3O2g00CUS1Kp,2ZPO1O3Q!t+$Q1Ef1Q!sz$Q1GQ1@!su+LQ1IQ!sk&L!sk&Q1Kp,1SO1O3g02;Dg00O;S1Mp,3memp,2spg02<N!ub$2=ap,1cO1O2S1N!tF$p,1Sp,2P0f6f5f4O:!tS,3!tS15!s+$!v:&O!s,%P!t`-P!t`$S1Q!tc$g02?<S1Rf4O1!tk&@L!tc-p,1c!tO1g02AZ!sB&2P0Q1NO3S1Sf7g02BaS1TQ!uL0!sg5f8f7f6f1O;O9!wl%DZS1Ug00E5S1V!sS$g01RnQ1<f0O2S1W!wK$EoS1XQ1Wg00FKS1Y!sO$Q!x8&!s%+@!uu/Z!uK$!s1$[O1O2O2O2g01aES1\!v_$?f9f1O1g01>UQ!z8%]O3O1!z<%i201xpB1120g02Cn!uM@Q1Sf8Q!uuF9!uw$2!uu&Q1UQ1Vp,1SQ1WO2Q!uY$Q1Y!s8%G!uP1!s/%[!uL'!s$&!uM$S1^Q!uK+:f1O1Q!uA/!u<'0XNS1_!ws$E<!vu$ScS1`Q1`!tW%g00EQS1a!s7$2f0Q!s1'Q1_f9g02FPS1bO2!ti'@!w;-@!tx1!s8%!~U$cO1S1dO1S1eO1S1fO1S1g!u<21S1h!t91H6S1iO2S1j!{B'@!t&-5!t?1!t+$k!sp'l!t%3m!t%1I`S1n!u<,!yQ/!uE/!s5%!u4$o!sp'pO1S1qO1S1r!t11s!t11KCS1t!t1&@!vJ:!s2+:O1S1uO1S1vO1S1w!u51!t-%x!t-1LkS1y!t-,@!u9:!v1+z!sv3{!sv1NNS1|!sv6!v=+p!ta5}!si1P0S1~!vt65!tm4uO1S20O1S2!sz2!s~$22!s~1Q\S23!ti0!xh/!t//!wl$S24!s{75!s{1SOS26!{/3!ui2!s%/@!#:?%!s$;S27!t/1U7S28!vo3!t/420!se'9!sv3:!sv1V`S2;!yg0!w#2!|`52<!si1XQS2=!yJ9!vd/vO1S2>!st3O1S2?!sv1Z<S2@!x_0!w_2@Q1f!sb'A!sq1B!sq1[aS2C!z=<!s8+eO1S2DO1S2E!tl5F!sy1]LS2G!wG9!s2'!u\9H!sn1_1S2I!~$3!s/'!w}5J!sd1`^S2K!y~9@Q!#4W32L!sd1bBS2M!w$3!tS+q!sd3N!sd1chS2Og02e;S2PO1!~<?@Q!|D9Q!sx-Q!ss$fRS2R!ss2!sy/!#3o22S!si4gjS2T!si/!uN/!#6U02U!sd4i=S2V!sd+!{n5!s%%!#6B62W!ss4jWS2X!ss/!v<7!#4T8Y!ss4koS2Z!th5!s%-!zu7[!sn4mFS2\!w%>!sq%D!tc7]!ss30JmQ!#D6%2^!u]3!s%$!}P3_Q1an010!s#$20000!s4>1!s4~!s4~!s4~!s4bS2`O2Q1XQ2`g011@S2a!wz'!#FT$2b!y+1Z!s<%cO1S2dO1S2eO2S2fO2O2f0g010XS2gQ2bQ!s?%hQ1XQ1aQ2bO2S2iQ1V!s4$e!tC%1aQ2fO2S2j!#Df$S2k!s/'l!sQ'!s_$mg00kYS2ng011]S2o!t0%f1O3pB0000i212HapB0121S2pQ2mQ2n!si'fO2!#En,1S2qg00oGS2r!#Fv'8O1S2sO2S2t!s\%p,1SO2!sh'!s@$u!s4%g0108S2v!sb$2sO2!t+-!u1$wQ!ux%1G!#BI$2xO2S2yQ!uu,x!uu,a!u@$!sH$z!so'S2{!s/'|!u@&!uh&x!uh,!ub'}!ub1z!ub3~!t\-;O1S30O2S31!t\,30!t\2!sH%!uM+S33!s/'4!t\030!t\435!t\032!t\236!t\,!yZ$37O2S38!t\-7!t\3!sH$9!t\,:!s/';!t\17!t\5<!t\19!t\3=!t\%g008<S3>p,1sO1O2S3?!t_-!s=+!te1!sT-@!tk,A!s/'B!tk1!sT&!tq5C!tq1@!tq3D!tq+6`S3E!tC,F!tq-E!tq9!sT-G!tq,H!s/'I!tq1E!tq;J!tq1G!tq3KQ2r!#R}$!|6$3L!|P'2ZPO2Q!|F'Q2v!sL,!|B23M!u]'12AS3N!u/,O!u]-N!u]9!sT-P!u],Q!s/'R!u]1N!u];S!u]1P!u]3Tf1g013ZS3Ug0144g014ZQ!#4Q%O2Q2ieS3VO1S3WQ3Qf5Q!s3%XQ3Hf8!s3&YQ3Af;!s3&ZQ3:f>!s3&[Q33fA!s3&\Q2{fE!s3&]Q2kg00UkS3^g015;S3_O1Q10Q3_O1g01i9S3`Q12!s3$6eS3a!s3':1S3bg017gS3c!s;'8RS3dg0191S3eQ3eg019QS3fg01:US3gQ!sQ&Q3dQ!sG$Q!sB$;9S3hQ12g01;dS3iQ12Q1aO2S3jg01<GS3kQ3jO4g01=QS3lO7Q!sr9Q!sm$Q!s]$B6S3mg01bAS3n!s<$!s~$2bO2S3oQ14Q2dO1O3S3pO4Q3lO7O7g01?7!t#,fO2S3qg01?Yf0f2Q3UQ1`g01@KS3rO2Q1D!s6&kf0f2O2Q3rO!uv$AW!u9%f1O3O4S3si224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!#Wi$Q1a!u}$Q2jO2f0i257__arith!sL$5i267__sat80!s7$6i27!s7%77!s7$7i28!s7&5!s7$8i29!s7&3!s7$9i2:!s7&1!s7$:i2;!s7%69!s7$;i2<!s7&6!s7$<i2=!s7&!s{%=!s='>!s=&!tK%>i2?!s7&8!s7$?!sv'@!t@&!u+%@!tF'A!s=&2!s7$A!tn'B!s=&4!s7$B!u>'C!s=&!tc%C!s+$7i2D!s=&!tA%Di2E!s7&!uD%E!s+$6S3tQ1_f8Q!#[H$!#[|+Q!#[w-!#Zd,:Q1iO2Q!#Yt-:Q1nO2S3uQ!#Y#-:Q!#Xz$x!s90yO2Q!#WM-:Q!#WH$}!s90~O2Q!#V0-:Q23O2Q!#UF-:Q26O2Q!#TP-:Q28O2Q!#Sk-:Q2;O2Q!#S;-:Q2=O2Q!#RV-:Q2@O2Q!#Qv-:Q2CO2Q!#Q6-:Q2GO2Q!#PY-:Q2IO2Q!#P--:Q2KO2Q!#O[-:Q2MO2Q!#O0-:Q2OQ!#N~%!#NN-!s>%!#NI$!#M{-!s>%!#Mv$!#MU-!s>%!#MP$!#Lx-!s>%!#Ls$!#LC-!s>%!#L>$!#Kk-!s>%!#Kf$!#K6-:Q2^O2Q!#J^~!#J^~!#J^~!#J^~1S3v!#<o$3vQ!#In&Q2hQ2lQ2pQ2qQ2tQ2wQ2yQ2|Q2}Q2~Q31Q34Q35Q36Q38Q3;Q3<Q3=Q3?Q3BQ3CQ3DQ3FQ3IQ3JQ3KQ3LQ3MQ3OQ3RQ3SQ3TQ3WQ3QQ3XQ3HQ3YQ3AQ3ZQ3:Q3[Q33Q3\Q2{Q3]Q2kQ3^Q!#;e-Q!#;`%Q!#;[%Q3b!#:28!#:I@Q3k!#:9%1hO2S3w!#:+%!s^BwQ3mQ!#:Y,Q3qQ3spB212!#6?$!#8/$!#9A-h!#@l%h!v{+!sI$!#7l$!#6F$!#7a$!#6;$!#60$:!s+$;!s+$<!s+$=!s2->!s+$?!sJ-@!s\-A!sn-B!t$-!#7T%!s+$D!s+$!#7>%Q1j!}<$!#746!#6y,;Q!#ij$s!s90tO2S3x!#6y/;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y4;!#6y9;!#6y9;!#6y9;!#6y9;!#6y9;!#6y9;!#6y9;!#6y~!#6y~!#6y~!#6ywS3y!#6k%y!#6k~!#6k~!#6k_mO2S3z!#6kHz!#6kTm!#6k%m!#6k~!#6k`3u!}-$!#6k6!#6X,<!#FP4<Q1yO2S3{!#6X/<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X4<!#6X9<!#6X9<!#6X9<!#6X9<!#6X9<!#6X9<!#6X9<!#6X~!#6X~!#6X~!#6XiS3|!#6J%|!#6J~!#6J~!#6J_sO2S3}!#6JH}!#6JTs!#6J%s!#6J~!#6Ja!#5u$!#6J6!#67,=!#Ef4=Q1|O2S3~!#67/=!#674=!#674=!#674=!#674=!#674=!#674=!#674=!#674=!#674=!#674=!#674=!#674=!#679=!#679=!#679=!#679=!#679=!#679=!#679=!#67~!#67~!#67~!#67[S4!#rr%40!#6%~!#6%~!#6%_xO2S41!#6%G41!#6%T!#xM&x!#6%~!#6%a!#5T$!#6%6!#5n,>!#D|4>Q1~O2S4!#5n0>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n4>!#5n9>!#5n9>!#5n9>!#5n9>!#5n9>!#5n9>!#5n9>!#5n~!#5n~!#5n~!#5nMS43!#5`%3!#5`~!#5`~!#5`_{O2S44!#5`H4!#5`T{!#5`%{!#5`~!#5`a~!|\$!#5`6!#5M,?!#D:4?Q23O2S45!#5M/?!#5M4?!#5M4?!#5M4?!#5M4?!#5M4?!#5M4?!#5M4?!#5M4?!#5M4?!#5M4?!#5M9?!#5M9?!#5M9?!#5M9?!#5M9?!#5M9?!#5M9?!#5M~!#5M~!#5M~!#5M?S46!#5?%6!#5?~!#5?~!#5?_}O2S47!#5?H7!#5?T}!#5?%}!#5?~!#5?`4!$&C;!#5+-@!#CP4@Q26O2S48!#5+/@!#5+4@!#5+4@!#5+4@!#5+4@!#5+4@!#5+4@!#5+4@!#5+4@!#5+4@!#5+9@!#5+9@!#5+9@!#5+9@!#5+9@!#5+9@!#5+9@!#5+~!#5+~!#5+~!#5+1S49!#4v%9!#4v~!#4v~!#4v^22O2S4:!#4vH:!#4vS22!v{%22!#4v~!#4va!#4I$!#4v6!#4c,A!#Bf4AQ28O2S4;!#4c/A!#4c4A!#4c4A!#4c4A!#4c4A!#4c4A!#4c4A!#4c4A!#4c4A!#4c9A!#4c9A!#4c9A!#4c9A!#4c9A!#4c9A!#4c9A!#4c~!#4c~!#4c~1S4<!#4U%<!#4U~!#4U~!#4U_5O2S4=!#4UH=!#4UT5!#4U%5!#4U~!#4Ua8!|2$!#4U6!#4B,B!#A|4BQ2;O2S4>!#4B/B!#4B4B!#4B4B!#4B4B!#4B4B!#4B4B!#4B4B!#4B4B!#4B9B!#4B9B!#4B9B!#4B9B!#4B9B!#4B9B!#4B9B!#4B~!#4B~!#4BqS4?!#44%?!#44~!#44~!#44_7O2S4@!#44H@!#44T!$bi%27!#44~!#44a;!{|$!#446!#3y,C!#A:4CQ2=O2S4A!#3y/C!#3y4C!#3y4C!#3y4C!#3y4C!#3y4C!#3y4C!#3y9C!#3y9C!#3y9C!#3y9C!#3y9C!#3y9C!#3y9C!#3y~!#3y~!#3ycS4B!#3k%B!#3k~!#3k~!#3k_:O2S4C!#3kHC!#3kT:!#3k%:!#3k~!#3ka>!{n$!#3k6!#3X,D!#@P4DQ2@O2S4D!#3X/D!#3X4D!#3X4D!#3X4D!#3X4D!#3X4D!#3X9D!#3X9D!#3X9D!#3X9D!#3X9D!#3X9D!#3X9D!#3X~!#3X~!#3XUS4E!#3J%E!#3J~!#3J~!#3J_<O2S4F!#3JHF!#3JT!#QB%2<!#3J~!#3JaA!{`$!#3J6!#37,E!#?f4EQ2CO2S4G!#37/E!#374E!#374E!#374E!#374E!#379E!#379E!#379E!#379E!#379E!#379E!#379E!#37~!#37~!#37GS4H!#3%%H!#3%~!#3%~!#3%_?O2S4I!#3%HI!#3%T!#P7%2?!#3%~!#3%aD!{R$!#3%6!~n-F!#>|4F!~k$S4J!~n0F!~n5F!~n5F!~n5F!~n:F!~n:F!~n:F!~n:F!~n:F!~n:F!~n:F!~n~!~n~!~n<S4K!~`&K!~`~!~`~!~`bBO2S4L!~`IL!~`U!#O+%2B!~`~!~`cG!~`<!~M-G!#>:4G!~J$S4M!~M0G!~M5G!~M5G!~M:G!~M:G!~M:G!~M:G!~M:G!~M:G!~M:G!~M~!~M~!~M-S4N!~?&N!~?~!~?~!~?bFO2S4O!~?IO!~?UF!~?&F!~?~!~?cJ!~?<!~+-H!#=P4H!~%$S4P!~+0H!~+5H!~+:H!~+:H!~+:H!~+:H!~+:H!~+:H!~+:H!~+~!~+{S4Q!}v&Q!}v~!}v~!}vbHO2S4R!}vIR!}vU!#Ln%2H!}v~!}vcM!}v<!}c-I!#<f4I!}`$S4S!}c0I!}c:I!}c:I!}c:I!}c:I!}c:I!}c:I!}c:I!}c~!}cmS4T!}U&T!}U~!}U~!}UbJO2S4U!}UIU!}UUJ!}U&J!}U~!}UcP!}U<!}B-J!#;|4J!}?,S4V!}B0J!}B:J!}B:J!}B:J!}B:J!}B:J!}B:J!}B~!}B_S4!&/7%4W!}4~!}4~!}4bLO2S4X!}4IX!}4UL!}4&L!}4~!}4cS!}4<!|y-K!#;:9K!|v,S4Y!|y0K!|y:K!|y:K!|y:K!|y:K!|y:K!|y~!|yQS4Z!|k&Z!|k~!|k~!|kbNO2S4[!|kI[!|kU!#TE%2N!|k~!|kcV!|k<!|S-L!#:K9L!|P,S4\!|S0L!|S:L!|S:L!|S:L!|S:L!|S~!|SCS4]!|E&]!|E~!|E~!|EbQO2S4^!|EI^!|EU!#Rl%2Q!|E~!|EcY!|E<!|,-M!#9W9M!|&,S4_!|,0M!|,:M!|,:M!|,:M!|,~!|,5S4!&-,%4`!{w~!{w~!{wbSO2S4a!{wIa!{wUS!{w&S!{w~!{wc\!{w<!{_-N!#8c9N!{\,S4b!{_0N!{_:N!{_:N!{_~!{Q%c!{Q&c!{Q~!{Q~!{QbUO2S4d!{QId!{QUU!{Q&U!{Q~!{Qc_!{Q<!{9-O!#7o9O!{6,S4e!{90O!{9:O!{9tS4f!{'&f!{'~!{'~!{'bWO2S4g!{'Ig!{'U!#WX%2W!{'~!{'cb!{'<!zk-P!#6{9P!zh,S4h!zk0P!zkfS4i!z]&i!z]~!z]~!z]bYO2S4j!z]Ij!z]UY!z]&Y!z]~!z]ce!z]<!zE-Q!#6/9Q!zB$S4k!zESS4l!z7&l!z7~!z7~!z7b[O2S4m!z7Im!z7U[!z7&[!z7~!z7ch!z7<!yw-R!#5;IS4n!yf&n!yf~!yf~!yfb]O2S4o!yfIo!yfU!#Y|%2]!yf~!yfck!yf<!yS5S4p!yE&p!yE~!yE~!yEb_O2S4q!yEIq!yEU_!yE&_!yE~!yEb3ti2F1bn0112F0102010!&J;$F!s:~!s:~!s:~!s:~!s:~!s:d!#3P,Rf7O1!{;%!s2%!{?&S4reQ4rg02n]f:Q1Rf8O1f7f6f3f0f2O7g00M]S4sQ1C!s%$Ug00N7S4tQ1Mg00PHS4up,2fxf8Q1FQ1<!&sA0!&sJ1!&lw0!s%&7!&mj14v!s/'!&pb/S4x!'2u&<Q4xO2dO3Q1=ef;g00QJS4yO5Q!t['0!t[7!s%$!s{3z!s{-z!s{+S4{g025=S4|f;Q1KQ!'1v7O!so+2O1S4}g026@S4~g00e:S50Q!s%7g00eY!tN+5!tY,52Q1Rf9!st$3Q4yO5O3!x1$!'68&0Q!'5\+7=S53!'8+$3Q1BO1S54!&X8&0TCS55f0g00UKS56Q54Q1QQ3^Q54O1S57!'8u%VKS58!'8n-2f1O2S59Q1Ef:!s2%:O!&fz%i2G1rpB112GO2O2i2H1RpB012HO2Q!y6-Q!y1$!wO+9!wO&!x'$O3S5;f<Q!wq8!wP$O3S5<Q4|f<Q4}Q4~Q!v3%:!v3@!'9E$P!se&=!vA$Q!v<%S5>Q!v7'Q55f0Q!v,%5=Q57O3S5?O2Q58O3S5@!sz&!uu%;f!t@$!&a7,!um$!uh%!uf>:Q5;f=Q!zKB!s%2@Q!{Z'!s$/S5A!uI&Bg0301S5Cf=!'7C'Q53g031@S5DQ12f;O2O5!v>'54Q!uE2<!uE7!x,'f0!uA8;Q5;f>!uA3!we%>!we0<!we4!w=%!tS2=!vr9!tH5<Q5;f?!tH11!tH&?!tH0=!y/=1Q!xy1!t_01Ef3f1O2Q1Ef>!te7!xQ>>Q5;fA!tA$S5E!v9/BQ5CfA!wi/Q!wd%?!wdA@!wdB!tN%!t:-3!v'&A!v'0?!v'=4!v'B6!v''A!v'8!sq/5!sqB7!#3?$FQ1EfB!st5!vw>BQ5;fE!z/4!vt$E!vt6C!vtAD!tW%G!{]?!u'+!uK?5:Q1EfE!uB5g031bQ4|fG!wN0E!wN&53f9g01^1S5H!t6&D!#4\&L!~9&IO2!sA$DQ1=f0!'HE,!tt$FfBQ1Ef9Q5I!t~$5I!&iT$Q55Q5IQ5?O2!s$$6f1!#ItB!#Ih-!#J$-!#Ita3Q3[Q3:!#It~!#It31!'9H:5!&mC$!#6F3JO2S5K!#JLG5KQ3mQ!&nI%!&n>$cO1O3!#J\M5!$E>%5JQ39!#J\~!#J\]!t{,!%{d%53!t{&e!zM$^g0337!{9,GO!|Z$LfIQ4}f1f@f1f0O2O5i2I2Hx!zk$I!s+$0O7!#;e?4{Q4|fH!|?0F!|?%S5M!#<#85A!#C'+5A!#C''Q4|Q5M!#B|&!'&j&1S5N!t%$1!uS$S5O!#5i+!#>I%!#8n$f0O2S5PQ1Ef;!uC$3!#3$2!u?>;!#7$%IQ4}Q5LO3S5Q!#4h54|Q5QQ5NQ!tT8!tK%<!tK7!tI>GQ5;fJ!#5}8J!#5}5H!#5}@I!#>YU=!ut&K!x50I!x5'R!v$:R!v$B>!v$1!#<i7!tF$L!tF0J!tF'S!#>q3!tF%S!tF<1Ef2f0!#;A$?!tL/!wF>KQ5;fN!wF9N!wF6L!wFAM!#>;G!t7'@!ux&N!ux0L!ux'T!te13!ux'T!ux?5!ux'B!ux/g01^O!uz;NQ5;fQ!uz9Q!uz6O!uzAP!uz=f5g00k>!tN2MQ5;fP!sw$S5U!s=+5!tQ&P!tQ6N!tQ+S5V!tT3FQ1EfO!#=x74@Q1MQ!t3-B!wI&P!wI0N!#B[,Q5Vf>f1O!#K1$@Q!#>=$5G!#>$/EfPf2!t>%012Ff;!#4@$Q5Ff2f1O1O6i2J3Hr!',u$Ji2K2!s2&KO4O4i2L4Hfr!vD%Li2M4Hms!s4%M!sp%n21!#aj$1012!#as%i2N1H!sK$Ni2O2R!sW%O!sW'01!sW,12!sW%P1epB212Pi2Q4Hfr1!sY$Qi2R3A1!u3%R!sf7!t?%!t:'S4Hms!sa%S!tm+!sT<T2R!sR%T!th=!tc'U2H!#;F$Ui2V2WS!s2$Vi2W2WZ!s2$Wi2X3H!ty&Xi2Y2HM!s2$Yi2Z3K1!t8%Zi2[3K1!tQ%[i2\4regs!s4$\i2]1!'>Y$]i2^2ob!s2$^i2_1m!s1$_i2`2SV!s2$`o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition eob_mem (m : word -> option byte) (ZP S op : Z) : word -> option byte :=
  if Z.land op 32 =? 0 then brk_mem m ZP S BAD (Some MSG_invalid_literal_length_code) else brk_mem m ZP S TYPE None.

Lemma blk_EOB : forall SV m ob op regs,
  KR regs -> MEMI SV m ob -> getr regs 13 = zw op -> 0 <= op < 256 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x730)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x768)) : word) (eob_mem m ZP S op) s6u_rom)
   /\ (forall r, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_2 ()) [] "#%jFp%1p%2p%3p%4p%5p%6p'2g015gS10g00m>S11Q11g002]S12g01DlS13O2Q12O2O1g0000S14g000SS15g0011S16Q!s%1g001VS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g002;Q14Q15Q19!sY%?O1S1@pB1!t=$Ag02:5Q12g003;Q!tE$3gS1B!t<$!t4&CO1S1DQ1>O2S1Eg004LS1Fp,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Vp,1sp,1cp,1rO3S1Gg006`S1Hp,1s!uh$8<S1I!s4+9YS1Jg00:gS1Kg00<3S1Lp,1Sg00=@!sM%O4S1MQ1JQ1KQ!sC+>\!sC,Nf0O<g02;Dg00O;S1Op,3mem!t}$g02<N!ud$2=ap,1cO1O2S1P!u=/P0f5f4f3O:g00@9S1QQ!vh$@SS1Rf2g00AUS1SQ1Dg00B8S1TQ!vM&B!vP+UO1S1VO1S1Wg00BVS1Xg00C2S1YQ1DQ1WO2dO3S1ZO2g00CUS1[f3O1O3g00DZS1\g00E5S1]g00EQS1^f4!sP$EoS1_f4Q1T!y#'<!t?%`O1S1aO2O2g02Cn!ui-!wG%!uU/g02AZ!x+'P0Q1PO3f7g02BaQ!vL0!sa5f8f7f6f2O;O9Q1>Q1\Q1]!wK%1RnS1bQ1=f0O2S1cO2Q1_Q1cg00FKS1dp,1S!u--6!vS'!s%2B!ve/e!s,%f!s,%gO1!s$/S1hO2!uh%1aES1iQ1QQ1@f9f1O1g01>US1jQ1?O1O3O1!{W%i201xpB1120f4Q!{&BQ1GQ!zj'Q!ze'Q1MQ1Nf5O<!us$Q!u|$Rf6Q!y$$!uW'!u6&kQ1XO3S1lO2Q1[!t;$O1O3!s`?!|z$mO1!s`&n!s`'ZP!s`@B!s`$!s]+o!s]&1S!t>C!zh$p!s_+q!s_$Q1d!v&$g00FhQ1GO1O2O1S1r!tPAm!tP-s!so-P0g00H?!so-t!so>f!sj+u!sj$g00IU!sb%1S1v!uEABQ1eO1S1w!tY-x!tY&MO1S1y!u9AwO1S1zO1S1{!sd&|!sd&NO1S1}!sd>9O1S1~!s\%20!u1'JmS21!y#'22!u4D8O1S23!u4,24!tN&kO1S25!u4@23O1S26!sa+7!sa&!uQ%zO1S2!t,$9O1S2:!v#A9!tQ-;!sn&{O1S2<!u9A!xr-2=!u{'KKS2>g00Kig00M1Q!v0&!|l+O3!s9'!y5$2?!t2Ap!t2-@!tj%2>Q1M!sk1A!uWA!sk/B!sk,N!sk1CO3!tU<V!sh-D!w1,!xY&EO3!#4M$!s$9g00M]S2FQ1E!s%$\g00N7S2GQ1Og00PHS2Hp,2fxf8!tD$=!tD'!#6:1B!#670!s%$26O!#5|+2I!s,%JO!#6<02K!u1&Lf;g00QJS2MO5Q!tD'0!tD7!#7O0!t$%!s}3N!s}&Og035HS2Pf;!#6_'f9O4Q2MO!{,$4Q1DO1S2QQ1Qg00ScS2Rg00TCS2Sf0g00UKS2TQ2Q!w<'W!t$&Ug00UkS2VQ2QO1S2WO3S2X!vq$VKS2YO3S2Z!w|,2f1O2S2[Q1Rf:f1O2O3!#8[&11rpB1121O2i221RpB0122O2f5!se,8Q!#7e?9Q!#7J?9Q!#72>9Q!#6o$r!s>5sO2Q!#5}39Q!#5j$v!s>5xO2Q!#5339Q!#4m$!#4e29Q20O2Q!#4=39Q24O2Q!#3m39Q27O2Q!#3:39Q!~z$!~r49Q!~Z$!}~49Q!}f$!}Q49Q!}9$!||19Q!|d$!|WC!so0:!wTA:!wT@:!wT::!wT::!wT::!wT::!wT::!wT::!wT::!wT::!wT::!wT::!wT::!wT7:!wTGQ!#4~,Q2GQ1O!#3V'<Q2Lf?Q!#3j12OQ2Pf?!#3#+=!#3#+2QQ!}}+!}t%>!}t/!}o'!}j+0!t{,<!xuA=!xu@=!xu:=!xu:=!xu:=!xu:=!xu:=!xu:=!xu:=!xu:=!xu:=!xu:=!xu:=!xu7=!xuH!sm/>!w3@>!w3:>!w3:>!w3:>!w3:>!w3:>!w3:>!w3:>!w3:>!w3:>!w3:>!w3:>!w37>!w3E!}$>@Q2LfC!}$9C!}$,A!}$?B!}$K@!xT@A!xT:A!xT:A!xT:A!xT:A!xT:A!xT:A!xT:A!xT:A!xT:A!xT:A!xT:A!xT7A!xTEp,5Hd_ZSg036\!x%$Q1TQ1gO1!#S\$hO4g00Vkg00WMS2\f!#Ez$;O1S2]O2S2^Q1^O2g00WkS2_!tJ$2Q!s<%3g00XNS2`!s6&!yk$`Q2\fEQ2]O2!s:$Q2RQ!s^,\fF!sA+3!z@>HQ2LfK!z@7RQ1Af2g0301S2afK!zM+g027=S2bg031@!#ZG$[aS2cO2S2dO5Q!sS237^S2eQ1jQ12O1O5n010!s#$20000!{>=J!{>@1!u_,G!u_,S2fg00YIS2gg00YjS2hg00[3S2iQ1OfJg00\:S2jfGg00]?S2k!sj$TQ12fHQ2V!tq%3g00]\S2l!s0$^dS2mg00_hS2nO4S2oO3S2pg00`mS2qQ2Yg00b6S2rg00bhg00d1S2sg00e:S2tQ!s%~tg00eYS2u!#IM$vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3Fg00f8S3!wr$1O2S3HQ3GQ1^O1O4S3IQ2VQ2hO1!#4^%2g00gAS3JQ2oQ3HO2Q!s1&!sY&2O3S3KeQ!xE&!sA$IO4eg00hFQ2hQ2pO2S3LO6g00hgS3M!sN+2TQ2hQ!t@,O3S3NO4S3OeQ3Og00ioS3P!sj$!t'$KQ2jfHQ!y@/I!y@,Q2lO3Q2mQ!y1$3QO3S3RQ3Nf0O4Q!tD%KQ3QQ!t1%SeQ3Sg00k>S3T!#3d+IQ2UO2S3UQ1[fJ!z?&kYS3VfFQ1XO4!#4O+!sJ$!v'$jfI!tc0J!tc<WQ3FO!s?%3VO2S3XeQ3Xeg00l5Q3WfI!sh$1!w<%m^S3YO2S3Zg00ngS3[Q12Q3YQ1!sm$4Q2VQ3Z!vU%\O3S3]eS3^Q3]Q3T!tu$]Q1^fKO2S3_Q1_fKQ1aO2S3`O2Q3VQ3TQ3_Q3`g00oGS3a!#5r$~O2S3b!sb%p,1SO2!s2%!s@&c!s4%g0108S3d!sZ+O2!~{+000S3eg010XS3fQ1kQ29O2S3gQ1_!so$kO2S3h!s}&29O!#d$$^g011@S3i!sX,j!s|'S3k!s/'l!t]'!sl$mQ3Vg011]S3n!s^%f1O3pB0000i232HapB0123S3oQ!sS$!sd&!t%,pB1!sF$pQ!tz&]O2S3qQ!to,]!to'Q!tj&!sH$r!tj,s!s/'t!t2&!tZ&]!tZ,!tT'u!tT1r!tT3v!tT&1TQ1!~8$wO2S3x!t\,3w!t\2!sH%y!t\,z!s/'{!t\03w!t\5|!t\1y!t\3}!t\'{O2S3~!tT,1{!tT2!sH$40!tT+4!#gg%S42!tT01{!tT443!tT0!sk,!tT&44!tT'!#gy%O2S45!tZ-!s=+!t`1!sT-6!tf,7!s/'8!tf1!sT&!tl59!tl16!tl3:!tl'H!t>,;!tl-H!tl9!sT-<!tl,=!s/'>!tl1H!tl;?!tl1<!tl3@Q3a!#A7%~O2S4A!~7'2ZPO2Q!~,'Q3d!sL,!~%24B!uX%g012AS4C!u/,D!u],!s=,!u]0!sT/E!u],F!s/'G!u]0!sT'!u]5H!u]1E!u]3If1g013ZS4Jg0144g014ZQ!#3+%O2Q3heS4KO1S4LQ4Ff5Q!s3%MQ4=f8!s3&NQ47f;!s3&OQ41f>!s3&PQ3zfA!s3&QQ3sfD!s3&RQ3kp-0Q12Q2Vg015;S4SO1Q10Q4SO1g016GQ1!#_8$4Tg016eS4UQ12!sB$7CS4Vg017gS4W!s;'8RS4Xg0191S4YQ4Yg019QS4Zg01:1S4[Q!sQ&Q4XQ!sG$Q!sB%US4\!sB:;9S4]Q12g01;dS4^Q1!#E|$S4_g01<GS4`g01<n!s>$7O2S4aO4g01=QS4bO7S4cg01>1!t+7f3O6S4dO7Q1jQ4YO1Q4cO8g01?7!sU,ZO2S4eg01?Yf0f2Q4JQ2Rg01@KS4fO2S4gQ1Q!s9&kf0f2O2Q4fO3dg01AW!t|%f1O3O4S4hi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y`$7i284__p!s4%8!x$&!#;p'0O!wp$!s4&1!y{07!s+$8f0Q1_fcQ1aO2fcf^O3i297__arith!t@$9i2:7__sat79!s7$:i2;!s7&7!s7$;i2<!s7&5!s7$<i2=!s7&3!s7$=i2>!s7&1!s7$>i2?!s7%6!s{%?i2@!s7&6!s7$@i2A!s7&!s{%A!s='B!s=&!tK%Bi2C!s7&8!s7$C!sv'D!t@&0!s7$D!tF'E!s=&2!s7$E!tn'F!s=&4!s7$F!u>'G!s=&!tc%G!s+$;i2H!s=&!tA%H!s+$:i2I!s=%8!tA%IQ3bQ3eQ3gQ3lQ3oQ3pQ3qQ3tQ3uQ3vQ3xQ3{Q3|Q3}Q3~Q42Q43Q44Q45Q48Q49Q4:Q4;Q4>Q4?Q4@Q4AQ4BQ4DQ4GQ4HQ4IQ!~\$Q!~U$Q!~N$Q!~G$Q!~@$Q!~9$Q!~21Q!~,/Q4TQ!}t&Q4V!{u7Q!}V9Q4dQ!}T9Q!}O$Q4ag01B6S4iQ!}U&aO2O4Q!}5%j!|m/jO8Q4eQ4!z+%!wE%!x`%6!{J%!{B2f1Q1_f0!sx%2Q1_f1!s2$!{B9!{`$c!{B'!s}$!{+&!x9%!xV%!xs%!s+$>!s+$?!s+$@!s+$A!s2-B!s+$C!sJ-D!s\-E!sn-F!t$-!yM&!s+$!yB&!s+$IO4!#HQ+!}k&g01B]Q2jfJ!#HP/K!#HP:4kQ3EO2S4l!#:I$4l!v8'3VO2S4meQ4meg01CbQ4k!#H\&3Q12O2S4nQ3[!s4%Q3EQ1aO4S4o!y=$nO1S4pO3S4qO2S4reS4sQ4rQ1XQ3VeQ3Veg01EKQ2jfK!tx0L!tx:Q4pO2S4teS4uQ4tQ1Xg01FUQ1OfOQ2jfL!sl0M!sl;2VQ11g01G_S4vQ2RO2O1S4wO4S4xeS4yQ4xg01HfS4zp,2fxQ1Og01J3S4{Q2~Q2TQ2RQ2YQ2VQ2RO1O3S4|g01K=S4}Q3\Q4qQ4wfM!tU&N!tU,S4~Q2l!tV%Q2K!#uu%2KQ1XQ1Y!s2%!$1L$50fPQ2Mg01LFS51Q3G!#vD,!#wV,2JO1S52!#v=/53O1S54Q2TQ3YQ2sQ2uO1!s4-tQ!#T?%55!s<-vO1S56!s7-wO1S57!s7-xO1S58!s7-yO1S59!s7-zO1S5:!s7-{O1S5;!s7-|O1S5<!s7-}O1S5=!s7-~O1S5>!s7,30O1S5?!s7-!u1$@!s7&!v7&B!v4'!#zj1!s2/:!#ya4!vR,A!vA/33!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40!uH1B!s40C!s40DO1Q2VQ3YO1O3!s$ES5B!sEAC!#D#$MPS5!t%$tQ3EO1S5EQ2TQ4nQ4o!s/&!#3?'2u!#~c<!s%~!s%[`!y`=!s${S5FO4!vU4!~%%Q!sB8v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!us932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=%4p!#3N>!s$IS5GQ2VQ4v!#4r$11Q4vQ4vO2O1S5H!sA2!s%%3YQ12O2Q13O2Q3Y!sQ%IO9S5JQ3NQ4J!#>\$NWS5KQ10!#e\$2S5LQ3[Q!s9,Q!sU$O4S5MO2Q1QQ5Lg01OaS5NQ1OQ!#>j$4fQ4|Q4}g01PcQ2K!#>]$g01R0Q12Q4~O2Q4wO5S5OQ!#fo&8Q5MO3dQ4gg01RPS5PQ14f0O1Q14f1O1!#eD&4f2O1f1f0!#rh%2Q1bf3f!uQ$bf3!#n]$S5Q!#FT$!sI,!#O7%bf2f0O2!sc&4f3O1!sA$!#o8%S5RQ5Q!sB&4O1!t$$!sB&g01SXf2!tJ%f0n20!#pB&12!s-%0i2J2b!#ou$Ji2K2b!#Pn$Ki2L1n!s1$LS5SQ!uR45RpB112J!s+$K!s+$LS5Tf0Q1=Q2LQ1[Q2KO1S5U!wo$2Q2K!wD%!uR$!sK%O!s1'5UO2O3dO4i2M1!#G\$MS5Vf4f3!u4&L!#t%-g01T<S5WQ2jfN!#Dy/O!#Ga:5Xg01UBS5YQ5JO1S5Z!wU%\Q2!vZ$2RQ!$9@$1VGS5[g01WPQ3\g01XYO2S5\Q5Z!#v,$YO3S5]!#sh/P!x1'^!#K_,1!tw%Y]S5_Q1OfQQ5XQ5JO4!#v71NQ50fQQ2MO5S5`!$<B-[Q3JQ!u/$ZbS5a!u/&b!$UW$1[eS5cQ5XfQg01\mS5d!sG&eO3!#uc%!#yG%!#uA%!#wc/!v[%O!v[0P!v[<fQ!vN0!uu2Q!uu'g!uu2Q!up%RQ5f!up7OQ2LfR!up&h!up5fQ!uc%Q5cQ5ffRQ!uQ:!#z4=PQ2LfS!t1&i!#z71afS!#yU'Q2bQ!#yk$!#y=:R!#y=4S5jO!$%X/!vy-Q!vy0R!vy<k!vy@S!vy'l!vy9TQ5k!vy7QQ2LfT!un&m!vy5k!vy/kfT!vy5!u@,R!u@0S!u@<nQ5Zf1!u@51R!#5:$S5oQ1RfT!uI'p!uI9UQ5n!uI7RQ2LfU!uI&q!s=+1!uI'n!uI/nfU!uI3!y<>TQ2LfW!t%&r!y<4W!y<NV!y<7s!y<0!vt%T!vt0U!vt<tQ5Zf3!vt86!vt%uQ1RfW!vt'v!vt9XQ2jfU!tB0V!tB<w!wF7UQ2LfX!vC&x!s=+4!wF'w!wF/wfX!wF4!u757!u7%yQ1RfX!u7'z!u79YQ2jfV!u70W!u7<{!u77VQ2LfY!u7&|!s=+5!u7'{!u7/{fY!u71!yU>XQ2Lf[!t#&}!yU4[!yUNZ!v0%~!yX260!yX0!ve29f1O2Q5~O3S61!v\9\Q2jfY!v\0Z!v\;62!v\7YQ2Lf\!u[%63!s=+8!v\&62!v\-62f\!v\2!tX+]Q2jfZ!tX0[!tX<4!tX7ZQ2Lf]!tX&!$33+9!tX'4!tX/4f]!tX/!x4>\Q2Lf_!s}&6!x44_!x4N^!~c667!~c1!v'$_Q2jf\!v'0]!v'<8!v'7]Q2Lf`!u+&9!s=+<!$'d+]!t,0^!t,<:!vU/:f`!vU1!tC0^Q2Lfa!tC&;!s=+=Q1[Q53O1S6<!sE&O3S6=f!#ua$0!sl&!sX3!tu%^!tu0_!tu<>Q54!tu+>faQ2VQ5DO1O3S6?!t}9_Q2Lfb!t}&@!s=+>Q6<!s=&!wr'ef0O1Q6=Q5SQ!#FJ&!#a2$53!$VO$6AQ6<!#FP%53!#FP16A!#FP'6<!#FP%!#FK$!}c'!sr,!#a~%53!#a~$6BQ6<O3g01^1S6CQ1>Q6<!yh$!uA0aQ2Lfd!u&$!s:+@f0!s9&O3i2N1b!w4$NS6Df1Q6Af0O6!sl2`Q2Lfc!v/&E!s=+?Q6A!s=&O3g028RS6F!#3j%@Q1ZQ2QeS6GO2S6H!x#,a!x#0b!x#<Ig0290S6JQ5CQ6GO2!x4$1[Q5AO1S6Kf<Q6GO1S6L!v}$>Q6KO2O6!vX&6HQ6KO3g0394fffefdQ2cfAQ!vI%1Rfb!$O,%>!sW%f0!$O8-!v0%fUQ!$D-$nO2f9Q1n!#ws$Q2SQ1nQ2X!#A/$O6!s{0o!s{5!$F3$!sz&Q!sz&o!sz%o!sz-o!sz-S6Mf`!t#&6K!sx1g02?<Q2cO1O1S6N!t%'!u}'NO2!t2%2UO2f0O6O9!#4u=BQ6BQ1>eff!y<1!$`2&2N!#i;,N!z;$Q1>eS6OQ2aff!#5<>!#M=+Q!$_R%ZQ2W!#;c$Y!$E|'!#5Y$Df!$Ak=!u5>CQ6Afg!u13!#7%$g!#7%ME!tN=!tL>eQ2Lfh!|#&P!tO4h!tONg!#8R6Q!#JM5!tP1EQ6Afi!uv9i!tMNG!uv7!t=5FQ6Afj!t=11!t=&j!t=H!#IK$H!t=5!w,>iQ2Lfl!w,&R!u^4l!tG4S6S!ua=k!w07T!#Ag0!tM0HQ6A!tM&!s:+3Q2OQ!t49!#H/$K!t45g01^OS6U!u];lQ2Lfo!u]&V!u]4o!x=Nn!uZ7W!uZ'f5Q3T!tK2kQ2Lfn!tK&X!s=+5!tK&n!tK9S6Y!ut3yQ1Rfm!tN7Zg034@S6[Q1OQ!t2-JQ6A!tI&Q6Yf:f1O6!sz&!#6X'Lf1O2S6\!#5`/Rfnf2!t6%!#:`$]fDf1f0O2S6^Q5y!#[R%2O6i2O3Hr!#?>$Oi2P2!s2&PO4O4i2Q4Hfr!v;%Qi2R4Hms!s4%R!sg%n211100001012!s/$0!sf%Mi2S2R!sR%S!sR'0!sR-!#^v$i2T1epB212Ti2U3A1!$#T$Ui2V3Hms!s3$V!#>8$i2W4__rc!s4$W!t#$Vi2X4Hinv!s4$X!taEY3Hfr!s3$Y!sSEZ2H!$nZ$Z!sRC!yS&!u\<!uW'[4Hsok!s4$[i2\3Hfb!s3$\i2]3Hv!s3%]i2^5Hpin!ut%^i2_4Hsc!sk%_i2`3Hs!u{%`i2a3H3!w'%a!#b2$iQ2fO1Q2g!$MJ$Q2qQ4fQ2rQ!$N]/6_Q!$N],iQ3KO1!$N:/6_O4eQ3LO6Q!$N$3!sc,O3S6`O4S6aeQ6aQ!$M{$3RQ6`!$MD2!sM%beQ6bQ!$J{$!$%O$!$$d$4yQ4xQ!$#b+Q!$#]-4fQ!$#]+6cQ!$#X0!$#F1!$#+%Q!$##5!s%$!#~w16dO1S6eQ!#xh'!#~w,!#~j'!#~b'!#~Z'!#~R'!#~J'!#~B'!#~:'!#~2'!#~&'!#}z'!#}r'!#}j8!s%/!u4$28!#ut56fO1Q!#z6A6g!#IK&Q5EQ!#mN,!#m>,5IO9S6hQ6`Q4JQ!#la3!s@$O4S6i!#la&Q!#l\1!wY%!#l</6i!#l<$Q!#hH<Q5WQ5XQ5YQ6hO1S6j!#gl7Q5[Q5\Q6j!#gX+6kQ!#gD3Q!#g?,6h!#OA'!#g'7Q5a!tA&l!#WJ'XfQQ5d!s=&mO!#ftH5fQ!u+06kQ!#f6?!tg/!#ez7!t_-ffRQ!tW:!#>L5!#efA!$`8,!#;^&!#eE:5k!uJ5!#d_>!uJ/!#dK7!uJ-kfT!uJ5!tF'nQ6j!#cy,6kQ!#c\?!tF/!#cH7!tF-nfU!tF3!vb7!#c4@!vb7!#bk35tQ6j!#bA,6kQ!#a|<5w!u<0!#a>7!u<-wfX!u<4!t4,!#`y;5{!t40!#`;7!t4-{fY!t41!vH7!#`#@!vH6!#_[46kQ!#_G<62!u&/!#^a8!u&,62f\!u&2!#^a,64!sr0!#]{7!sr-4f]!sr/!ut6!#]gA!ut7!#]F868!th0!#\`46:!th/:f`!th1!s]%!#[H1!#:n$n!#[z,o!#[zD6>Q6e!t7$!#[>2!#[&0n!#[&8o!#[&46d!#[&%pQ6n!#[&%6d!#[&2p!#[&+n!#[&<!sr$!#Sm%6d!#[&%qQ6nO3!#U\&nQ!#Z@$p!#Z@,!#Z+0p!#Z+'Q!#Z#$!#Yn'6IQ6JQ6g!#Y?/6fO1S6rQ!#Y8+r!#Y81rO3g031bfeQ2efAQ6Mf0!$K?B!$K3,!$KK-!$K?a3zQ4PQ41!$K?-Q!$K91g01i9!zU$!$K@+!$K%9!$J~?_Q4`!$Jy%6fO2S6s!$J|%!s^A6sQ4ig01bA!sl$!$Ka$kO2Q15Q1zO1O3!sm&O7!$K[:Q!$Hx&!tG$Q1_Q6fQ40O!|b$!sI$!$K#~!$K#Q!t{,2e!t{%2e!t{&ef]O7!#\c@q!#\c86Og025=S6tffQ!%Hr%!$jT&1S6ug026@Q2x!tB$S6v!#31,Q!|_'!#Ns%S6wQ1RfC!$/3$!#\BPp!#\B76tfgQ6uQ!tE8!t<%D!t<7!#6_6!#[t@!#6_6!#[SGp!#[S76tfi!u/BF!u/1!t'5FQ6p!#[A76tfj!t'<1R!$3T$!#\R$!t1-!v27!#Zy@!v27!#ZUAp!#ZU8tfl!u#?5!u#'J!u#0!#ZW4!#ZCA!u#7!#Yz7!#YfA!sn3S6xO3Q6ZQ!#Y@6p!#Y@'x!#Y@56\Q6]Q!#Xk'O1O!$XW$O!s+$PO4O4!s0$Q!s+$!#XL+0!#Uh=S!#UhB!s+$U!s+$!#X3%!s+$!#X'%!s+$X!#VzGY!sLH!#Wni!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!sp$af0O1n10212N1!vI$21112T1112L!sN$N!s+$P!#3y=DQ2LfG!}p62PfG!xy+fEO!%5f=F!#ja>ei2b4HdZS!tY$bi2c2_H!sC$ci2d3K1!$<u$d!v47!vZ/i2e3K1!s3%e!sSEf2K!tQ%f!sR=i2g3HK'!tg$gi2h2W!ts%hi2i3Hop!sf$ii2j3H1!#`x$ji2k2H!x6%ki2l2HK!s2$li2m4regs!s4$mi2n2!se&ni2o2o!#u@$oi2p1m!s1$pi2q2S!zA%qo").
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
