(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        If6a_3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's length / distance decode blocks (the twins of
   J6U/If6_3.v's): the length base and extra bits (LEN, which spills s0 / t4 to 48 / 56(sp)), the refill before the
   distance (DRF), the distance-code lookup (DLK, the join DJD, the second level DL2).
   - KCa: the loop constants that no path of the loop ever overwrites (KREGSa less the exit pointers t2 / t3 / t4 /
     t5 / s0 / s2, which the length and copy paths spill to the frame and reload);
   - the frame spills extend the saved-slot list: MEMIa (SVlen ZP SV) holds the spilled exit pointers as frame
     slots, so every later block (SV-polymorphic) keeps them; MEMI_unspillA drops them again after the reloads. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_2 If6_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_If6a_3 () := KReplay.lz_vm "#$ikI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>3na!t'$5stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u7G1C=!tmT4D17b3DUA3Tr23J6A6If6a_33FXG3KCaC9!syT3J6S:InffastCtx6ffx_of!vYf<InflateState:is_lenbits!trZ8ISLayout<codeptr_addrC<!vbe8If!u,$a6LFIX6a!szqD!sz%!vnycode!t%s;is_dist!t&$!v%f;!ys,a6MEMINV!s}dD6A6Segs6a8s6a_segs!~Km7arr_len!vws9ic_outbufC46Stdlib5Lists4List2InK!#7`@1!#6X=Z!#63-!#7`6!sEB1!ucf;!uc&Fast7x_dmask!#7K15Logic2eq00C8!t?UPropExec4getrK!#:%C1K!tL74True01C!se@4BvWf!#4XU2E1:SymEx2Expr2zw!uw83and00C5!xt&6ZArith6BinInt1Z2le!xY@1!s`>t!sB<3pow!sC<4land!#94d8ctab!|J$!#3?e5IfShA?!#4:&_cellsA!#4Ar9MEMI_FINV!x]Y6MemRel5!tl$!#39r7!uo$at!tiZSymAux:f!tj$_get!v[s:!v[$saved!v\`4cell!zx=addC!|V78eq_ind_r!sa=sub!#;gz!#@[]7InflMem?land_ones_range!u><>pow_pos_nonnegI!#5/<!#3]<:pow!sf&!#9w'9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!{_tis_bitsK!#96:1!#Iu;:comparison!v'>7!sL%e!#<b<list01I!vH5:ZM!s1';!s|%!ug$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#P2<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#A?<!ur%1!sF<!#Pf&2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!wX?bool!#S\-!sF81!t@A=!t@0C!zH<4fi!#>E[!#5&&>ctab_read!}x$!#7A<mul!|@@3!sD@!y$J5!ziF5!~cB2K!v{@!~c03!teD5Psatz!s{P2!s{K6!sOK4!|7>3Pol!#K3A3!u3N!woJ!#3ZF!~=F!sIF5!sIE7!#K~9x!#K~`3rdn!#3eC1!#\W:?!s<26BvBase=bytes_le_to_Z!#Qkscode_!#@yf!so+!#@yA=pow_le_mono_rC;!#F0`7ShadowA3SHB!#RBq6x_last!s|r5x_end!#Ng=xor!#QOc5zaluwK!#cX?5Instr5aluop03I!{]U6CatSim6msteps!#UHamkst!#[}m7s6a_rom!vhY9!vh%Tac6reg_in!#=4A2!#Rml8memi_sh!#exs8ic_input!#^5ts_window!~&k4shz0!~wlshz!x,,!#_w$7ListDef6Forall02I!#T-[Ex28sidecond00C!snac_denot!zsc3mkEC!zp;3app!{|dNoVals!smc2F0!uadF0'K!x'i5K!#6tb4e!#KG$!sni:!snj3!snj9!snj6!snj1!xfj1!#;mF;branch_!sX$2!ztc=symex!#MZ$l!#A`<6of_na!#fp<9mod_small!#OX5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#`k8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~E!#5v[!#m/-ed!#>Ql;ctab_sh0_rd!#f_r>ifp_r!#x^o!#{a'8ROD6a_LO!s|wHI!s|p9IMG6a_TOP!#>jB1!#=z_9scs!#={h=!t^%_o!~4$!#dv73and!t~[!t7,7pins_okI!#7]h0!#WiJ5!sOK7!}eevv!vDc8vb_go!#AKe8f!soj7rg!so$!#FZ_6region00K!slg!|Ja7flat_ok!#FY<snd!t0`6sok!t/@fs!#|n=div!#q-Bdiv!#q-I7div_mo!#un83no!tV==mod_pos_bou!#Vg=!sM$neg!sM25!#;}$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#`wE!#_f85False0!#J3c8!{`&!|Qd;!#C-$s!v@$!#9ee!$<|$26fast!$<{W!tl04RVal!}N`9sym_state01!#3,`sentry00I!t]j!#SP`3run!xjd!uH$!t]%!~o<6length!$GY=N00!$3P@;bv_unsigned!sPA5bv_eq!#6A`regs_ok!#5|a_reg!#:>dchang!$,/Z!sn-sr_pins!uJ`5sr_i!#93ainv!vyc4s_pc!sh`9mem!#E7^!v-+_log!$&|9x!$Kbs9KCa_frame!$1~;tra!xRb6sr_getC3!|s%7tactics<f_equal_hel!#^Xc:!#gV$_sub!sqV!#p^-<!#|U+op!$9-xop!trb=!sm&!#rP%!ssa>zalu_srl!#Wy%!wPX!#K5-zalu!#oiM7!#Bj@po!#uxb>shiftr_lt_pow2!|Qr6djd_pc!u;<8eqb_spec!$,`;7reflect!$5l=3eqb!#;S;4negb!#`ki5!wS=add_0_r!t7j@!snj<!snj4!{^d6szwrap!$%;D4!#6L\Aux>!t5%32!}e&!#t]rcode_val!}'c!sn'!#4R$!#KbE1!#5kc!#7_'val!~Dr<land_negmask!z1j;!snj8!snjA!#kWS1".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition KCa (sp ZP S I0 P0 : Z) (x : ffx) (LB LC DC : Z) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw sp /\ getr regs 9 = zw SHB /\ getr regs 12 = zw ZP /\ getr regs 19 = zw S
  /\ getr regs 27 = zw (I0 + x_last x) /\ getr regs 26 = zw (P0 + x_end x)
  /\ getr regs 25 = zw LC /\ getr regs 24 = zw DC
  /\ getr regs 20 = zw (Z.lxor (zaluw ALU_SLL (-1) LB) (-1)) /\ getr regs 5 = zw (-1) /\ getr regs 31 = zw 2.

Definition kca_list : list reg := [2; 9; 12; 19; 27; 26; 25; 24; 20; 5; 31]%bv.
Definition kca_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kca_list.

Lemma KCa_frame : forall sp ZP S I0 P0 x LB LC DC regs R L,
  kca_kept L = true ->
  KCa sp ZP S I0 P0 x LB LC DC regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) ->
  KCa sp ZP S I0 P0 x LB LC DC R.
Proof.
  intros sp ZP S I0 P0 x LB LC DC regs R L HL HK Hfr.
  unfold kca_kept, kca_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCa in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

Lemma KREGSa_KCa : forall sp ZP S I0 P0 x LB LC DC regs,
  KREGSa sp ZP S I0 P0 x LB LC DC regs -> KCa sp ZP S I0 P0 x LB LC DC regs.
Proof. unfold KREGSa, KCa. tauto. Qed.

Lemma KCa_KREGSa : forall sp ZP S I0 P0 x LB LC DC regs,
  KCa sp ZP S I0 P0 x LB LC DC regs ->
  getr regs 7 = zw (ZP + 8) -> getr regs 28 = zw (ZP + 32) -> getr regs 29 = zw (ZP + 24) ->
  getr regs 30 = zw (shadow_of (ZP + 8)) -> getr regs 8 = zw (shadow_of (ZP + 32)) -> getr regs 18 = zw (shadow_of ZP) ->
  KREGSa sp ZP S I0 P0 x LB LC DC regs.
Proof. unfold KREGSa, KCa. tauto. Qed.

(** frame slots the walk may store into: none of the slot list's ranges meets [o, o + w) *)
Definition sv_free (SV : list (Z * nat * Z)) (o : Z) (w : nat) : Prop :=
  forall e, In e SV -> let '(o', w', _) := e in o' + Z.of_nat w' <= o \/ o + Z.of_nat w <= o'.

(* the length path's spills: s0 (the shadow pointer of avail_out) at 48(sp), t4 (&next_out) at 56(sp) *)
Definition SVlen (ZP : Z) (SV : list (Z * nat * Z)) : list (Z * nat * Z) :=
  (56, 8%nat, ZP + 24) :: (48, 8%nat, shadow_of (ZP + 32)) :: SV.

Lemma sv_free_SAVEDa : forall S P0 WB ZP regs0 x o, (o = 0 \/ o = 24 \/ o = 48 \/ o = 56) ->
  sv_free (SAVEDa S P0 WB ZP regs0 x) o 8.
Proof.
  intros S P0 WB ZP regs0 x o Ho e He. unfold SAVEDa in He. cbv beta zeta in He.
  repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He.
Qed.

Lemma land_negmask : forall h e, 0 <= e < 32 -> 0 <= h < 2 ^ 64 -> Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof. intros h e He Hh. rewrite Z.land_comm. apply negmask_land; lia. Qed.

(** where the distance-code join DJD goes: distance base, invalid code, second level *)
Definition djd_pc (op : Z) : word :=
  if negb (Z.land op 16 =? 0) then ((waddr! (AddrA.f_inflate_fast + 0x554)) : word)
  else if negb (Z.land op 64 =? 0) then ((waddr! (AddrA.f_inflate_fast + 0xe60)) : word)
  else ((waddr! (AddrA.f_inflate_fast + 0x4d0)) : word).

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : iff_pre s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) LFIX6a DFIX6a.
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrA.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 240 < 2 ^ 63 := proj2 (ifp_sp C).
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
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).
Let Hrng_f := fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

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
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31 & K7 & K28 & K29 & K30 & K8 & K18).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (ifp_r_lencode C) | exact (ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 0); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 1); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 2); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
(*      (           ):          's text-local symex_open (Ifw1         ,     copy, word for word), the five
   assertions left open as goals; ob_sc in two parts as well *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.

Local Notation KC := (@KCa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31).
(* a code-table entry byte's shadow read against a frame store (IfShA.ctab_sh_sep) *)
Local Ltac ctsep cp i :=
  first [ solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 0 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 1 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 2 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 3 _ sp 240); ct0fin] ].

(** the code tables lie apart from the frame (the state block, or the fixed tables in .rodata below the stack) *)
(*      (           ): ob_vb in two parts; sh_sep (ShadowSym) with its lias over the two range facts alone first,
   then sh_sep itself (sh_sepq) *)
Local Ltac ob_vb_a := cbn [vb_goals]; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_b := symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sh_sepf :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  end.
(* k70: the shadowed address may need context bounds (I0 + fin in the input range): a middle try that takes only a range
   whose base occurs in the address, checks the two frame-bound premises over the range facts first, and runs the
   membership lia with the context's disjunctions cleared *)
Local Ltac clear_dj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac sh_sepg :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  end.
Local Ltac sh_sepq := first [ sh_sepf | sh_sepg | sh_sep ].
Lemma lc_frame_sep : LC + 4 * LCN <= sp \/ sp + 240 <= LC.
Proof.
  pose proof (ifp_r_lencode C) as Hr. pose proof (ifp_RO C) as HRO. pose proof (ifp_sp C) as Hsp. pose proof Hd_spS as Hd.
  unfold sep in Hd. revert Hr. generalize (is_lencode s) as cp. intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *; lia.
Qed.
Lemma dc_frame_sep : DC + 4 * DCN <= sp \/ sp + 240 <= DC.
Proof.
  pose proof (ifp_r_distcode C) as Hr. pose proof (ifp_RO C) as HRO. pose proof (ifp_sp C) as Hsp. pose proof Hd_spS as Hd.
  unfold sep in Hd. revert Hr. generalize (is_distcode s) as cp. intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *; lia.
Qed.
Lemma shadow_of_lt63 : forall x, 0 <= x < 2 ^ 63 -> 0 <= shadow_of x < 2 ^ 63.
Proof. intros x Hx. rewrite shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. Qed.

(** the frame side of a spill *)
Lemma fcells_store_freeA : forall SV m o bs,
  fcells s6a_segs sp m SV -> SVok SV -> 0 <= o -> o + Z.of_nat (length bs) <= 240 ->
  (forall e, In e SV -> let '(o', w', _) := e in o' + Z.of_nat w' <= o \/ o + Z.of_nat (length bs) <= o') ->
  fcells s6a_segs sp (wbytes m (zw (sp + o)) bs) SV.
Proof.
  induction SV as [|[[o' w'] v'] SV IH]; intros m o bs HS HSV Ho1 Ho2 Hfr; [apply fcells_nil|].
  apply fcells_cons_inv in HS as [Hc HS]. apply fcells_cons.
  - pose proof (HSV (o', w', v') (or_introl eq_refl)) as Hb. pose proof (Hfr (o', w', v') (or_introl eq_refl)) as Hd. cbn in Hb, Hd.
    apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia].
  - apply IH; [exact HS | intros e He; exact (HSV e (or_intror He)) | lia | lia | intros e He; exact (Hfr e (or_intror He))].
Qed.

Lemma MEMI_spillA : forall SV m ob o v,
  MEMIa SV m ob -> sv_free SV o 8 -> 0 <= o -> o + 8 <= 240 ->
  MEMIa ((o, 8%nat, v) :: SV) (wbytes m (zw (sp + o)) (Z_to_le_bytes 8 v)) ob.
Proof.
  intros SV m ob o v (HF & HS & HSV & HC & HL & HB) Hfree Ho1 Ho2.
  split; [apply (FINV_store_sp C); [exact HF | lia | cbn; lia]|].
  split.
  { apply fcells_cons; [apply cell_write_same; [lia | cbn; lia]|].
    apply (fcells_store_freeA SV m o); [exact HS | exact HSV | lia | rewrite length_Z_to_le_bytes; cbn; lia |].
    rewrite length_Z_to_le_bytes. exact Hfree. }
  split; [intros e He; destruct He as [<-|He]; [cbn; lia | exact (HSV e He)]|].
  split; [apply (out_store_sp C); [exact HC | lia | cbn; lia]|].
  split; [exact HL | exact HB].
Qed.

Lemma MEMI_unspillA : forall SV e m ob, MEMIa (e :: SV) m ob -> MEMIa SV m ob.
Proof.
  intros SV [[o w] v] m ob (HF & HS & HSV & HC & HL & HB). apply fcells_cons_inv in HS as [_ HS].
  split; [exact HF|]. split; [exact HS|]. split; [intros e He; exact (HSV e (or_intror He))|].
  split; [exact HC|]. split; [exact HL | exact HB].
Qed.

Lemma MEMI_SVlen : forall SV m ob,
  MEMIa SV m ob -> sv_free SV 48 8 -> sv_free SV 56 8 ->
  MEMIa (SVlen ZP SV) (wbytes (wbytes m (zw (sp + 48)) (Z_to_le_bytes 8 (shadow_of (ZP + 32)))) (zw (sp + 56)) (Z_to_le_bytes 8 (ZP + 24))) ob.
Proof.
  intros SV m ob HM H48 H56. unfold SVlen.
  apply MEMI_spillA; [apply MEMI_spillA; [exact HM | exact H48 | lia | lia] | | lia | lia].
  intros e He. destruct He as [<-|He]; [cbn; lia | exact (H56 e He)].
Qed.

(** LEN: +0x3c4 .. +0x42c, the length base: the spills, the value's shadow check (shz0) and read, the extra bits
    (one input byte, with its shadow check, when bits < extra) *)
Lemma blk_LENa : forall SV m ob idx hold bits fin regs,
  KRa regs -> MEMIa SV m ob -> sv_free SV 48 8 -> sv_free SV 56 8 -> 0 <= idx < LCN ->
  getr regs 11 = zw (LC + 4 * idx) -> getr regs 13 = zw (code_op (code_at s (is_lencode s) idx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> getr regs 14 = zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 <> 0 -> bits < code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 ->
     fin + 1 <= IN /\ code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 <= bits + 8) ->
  let '(fin', hold', bits', len) := If6_3.len_step (ic_input c) fin hold bits (code_val (code_at s (is_lencode s) idx))
                                       (code_op (code_at s (is_lencode s) idx) mod 2 ^ 4) in
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa (SVlen ZP SV) m' ob
   /\ getr R 22 = zw hold' /\ getr R 23 = zw bits' /\ getr R 14 = zw (I0 + fin') /\ getr R 8 = zw len
   /\ (forall r, reg_in r [8; 10; 11; 13; 14; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob idx hold bits fin regs HK HM H48 H56 Hidx H11 H13 H22 H23 H14 Hbits Hhold Hfin Hpull.
  pose proof (lencode_cellsA C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (MEMI_SVlen SV m ob HM H48 H56) as HM'.
  set (here := code_at s (is_lencode s) idx) in *. set (op := code_op here) in *.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval.
  assert (He : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
  set (e := op mod 2 ^ 4) in *.
  assert (He16 : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  pose proof (ctab_read_val s6a_segs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  pose proof HK as HK'. kra_destr HK. unfold SHB in K9.
  pose proof (FINV_map_sp _ m (MEMI_FINV SV m ob HM)) as WF.
  pose proof lc_frame_sep as Hlcf. pose proof Hd_spI as HdspI. unfold sep in HdspI.
  pose proof (shadow_of_lt63 (ZP + 32) ltac:(lia)) as Hsh32. pose proof Hinp_b as Hinb.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  shf SV m ob HM. clear_layout. clear HM.
  unfold If6_3.len_step.
  destruct (Z.eqb_spec e 0) as [He0|He0].
  - symex_open s6a_segs fastCa 20%nat [false; true] [RVal (ELit 0); RVal (EVar 39%nat)]
      [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
       (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
       (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63)] NoRegions
      [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
    (*      (           ): the assertions one goal per sentence (ob_sok 5, ob_vb 22, ob_sc 6 goals) *)
    5: ob_sok_a.
    9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb.
    3: ob_vb_a.
    24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
    2: ob_pins.
    1: ob_sc_a.
    6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    (*      (           ): the 6 all: sentences here, one goal per sentence (4 goals, last first) *)
    4: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    3: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    2: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    1: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-0" G end.
    exists R. eexists. split; [exact Hms|].
    split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
    split; [exact HM'|].
    symex_reg HR (8%bv : reg) as A8.
    split; [rewrite (Hfr 22%bv eq_refl); exact H22|]. split; [rewrite (Hfr 23%bv eq_refl); exact H23|].
    split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite A8; reflexivity|].
    split; [fr_weak Hfr|]. lia.
  - destruct (Z.ltb_spec bits e) as [Hlt|Hge].
    + destruct (Hpull He0 Hlt) as [Hin1 Hle8].
      specialize (ShI ltac:(lia)).
      assert (HIb : I0 + IN <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_I; lia).
      destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01].
      pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
      assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
        by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
      set (h1 := hold + arr_get (ic_input c) fin * 2 ^ bits) in *.
      assert (Eh1 : h1 = hold + arr_get (ic_input c) fin * 2 ^ bits) by reflexivity.
      assert (Hh1 : 0 <= h1 < 2 ^ (bits + 8)).
      { subst h1. pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)) as Hp2b. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. first [ (clear - Hp2b Hhold Hv00 Hv01; nia) | nia ]. }
      pose proof (Z.pow_le_mono_r 2 (bits + 8) 23 ltac:(lia) ltac:(lia)) as Hpb8. change (2 ^ 23) with 8388608 in Hpb8.
      assert (Hmask : Z.land h1 (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h1 mod 2 ^ e) by (rewrite Z.land_comm; apply negmask_land; lia).
      assert (ZS : zalu ALU_SRL h1 e = h1 / 2 ^ e) by (apply zalu_srl_small; lia).
      destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk & Ha & RK).
      destruct (Z.eqb_spec k 0) as [E|E];
        [ pose proof I as SL | pose proof (addr_slow1 (I0 + fin) k ltac:(lia) Ha E) as SL ].
        (*      (           ): the 2 runs of this dispatch, each in its own sentences, last first *)
        2: symex_open s6a_segs fastCa 30%nat [false; false; false; true; true] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
            [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
             (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
            [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
             (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 8); (44%nat, 256)] NoRegions
            [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp; k; arr_get (ic_input c) fin] NoVals F0 F0'
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
        (*      (           ): the assertions one goal per sentence (ob_sok 7, ob_vb 26, ob_sc 13 goals) *)
        6: ob_sok_a.
        12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b.
        5: ob_fb.
        4: ob_vb_a.
        29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b.
        3: ob_pins.
        2: ob_sc_a.
        14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b.
        1: symex_open s6a_segs fastCa 30%nat [false; false; false; false] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
            [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
             (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
            [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
             (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 8); (44%nat, 256)] NoRegions
            [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp; k; arr_get (ic_input c) fin] NoVals F0 F0'
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
        (*      (           ): the assertions one goal per sentence (ob_sok 7, ob_vb 26, ob_sc 12 goals) *)
        5: ob_sok_a.
        11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb.
        3: ob_vb_a.
        28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc_a.
        12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
      (*      (           ): the 8 all: sentences here, one goal per sentence (12 goals, last first) *)
      12: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      11: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      11: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      10: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      10: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      9: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      9: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      8: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      8: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      7: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      7: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      6: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      6: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      5: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      5: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      4: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      4: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      3: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      3: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      2: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      2: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      1: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx).
      1: (try sh_sepq); (try (rewrite ?He; lia)); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-lt" G end.
      (*      (           ): the 4 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (exists R; eexists; split; [exact Hms|]); (split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|]); (split; [exact HM'|]); (symex_reg HR (8%bv : reg) as A8; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23;
           symex_reg HR (14%bv : reg) as A14).
      1: (exists R; eexists; split; [exact Hms|]); (split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|]); (split; [exact HM'|]); (symex_reg HR (8%bv : reg) as A8; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23;
           symex_reg HR (14%bv : reg) as A14).
      (*      (           ): the 1 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [rewrite A22; rewrite ?Z0;
                   first [ rewrite zalu_srl_small by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      1: (split; [rewrite A22; rewrite ?Z0;
                   first [ rewrite zalu_srl_small by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      (*      (           ): the 2 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|]); (split; [rewrite A14; f_equal; lia|]).
      1: (split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|]); (split; [rewrite A14; f_equal; lia|]).
      (*      (           ): the 1 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [rewrite A8; rewrite ?Z0;
                   first [ rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; f_equal; lia
                         | rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      1: (split; [rewrite A8; rewrite ?Z0;
                   first [ rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; f_equal; lia
                         | rewrite land_negmask by (first [ (subst h1; clear - Hh1 Hpb8 He16; lia) | (subst h1; nia) ]); f_equal; f_equal; lia ] |]).
      (*      (           ): the 2 all: sentences here, one goal per sentence (2 goals, last first) *)
      2: (split; [fr_weak Hfr|]); (split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia).
      1: (split; [fr_weak Hfr|]); (split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia).
    + assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = hold mod 2 ^ e) by (rewrite Z.land_comm; apply negmask_land; lia).
      assert (ZS : zalu ALU_SRL hold e = hold / 2 ^ e) by (apply zalu_srl_small; lia).
      pose proof (Z.mod_pos_bound hold (2 ^ e) Hpe0) as Hhm.
      symex_open s6a_segs fastCa 20%nat [false; false; true] [RVal (ELit 0); RVal (EVar 39%nat)]
        [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
         (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
         (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63)] NoRegions
        [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp] NoVals F0 F0'
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
        (*      (           ): the assertions one goal per sentence (ob_sok 5, ob_vb 22, ob_sc 7 goals) *)
        5: ob_sok_a.
        9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb.
        3: ob_vb_a.
        24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc_a.
        7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
      (*      (           ): the 6 all: sentences here, one goal per sentence (4 goals, last first) *)
      4: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      3: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      2: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      1: (try side); (try (rewrite (Z.mod_small _ (2 ^ 64)) by lia)); (try ct0 (is_lencode s) idx); (try ctsep (is_lencode s) idx); (try (rewrite ?He; lia)); (guards).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-ge" G end.
      exists R. eexists. split; [exact Hms|].
      split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
      split; [exact HM'|].
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
      split; [rewrite A22;
              first [ rewrite zalu_srl_small by lia; f_equal; f_equal; lia ] |].
      split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [rewrite (Hfr 14%bv eq_refl); exact H14|].
      split; [rewrite A8;
              first [ rewrite land_negmask by lia; f_equal; f_equal; f_equal; lia
                    | rewrite land_negmask by lia; f_equal; f_equal; lia ] |].
      split; [fr_weak Hfr|].
      split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia.
Qed.

(** DRF: +0x42c .. +0x47c, the refill before the distance code: the code of L0 at other addresses *)
Lemma blk_DRFa : forall SV m ob fin hold bits regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 14 = zw (I0 + fin) -> getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := If6_2.refill2 (ic_input c) fin hold bits in
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom)
    /\ KC R /\ getr R 14 = zw (I0 + fin') /\ getr R 22 = zw hold' /\ getr R 23 = zw bits'
    /\ (forall r, reg_in r [10; 11; 13; 14; 15; 22; 23]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H14 H22 H23 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof Hinp_b as Hinb. unfold If6_2.refill2. clear_layout.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    shf SV m ob HM. specialize (ShI ltac:(lia)). clear HM.
    assert (HIb : I0 + IN <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_I; lia).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    destruct (sh_byte s6a_segs m I0 IN (I0 + (fin + 1)) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
    replace (I0 + (fin + 1)) with (I0 + fin + 1) in RK2 by lia.
    destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
      [ pose proof I as SL1; pose proof I as SL2
      | pose proof I as SL1; pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) ltac:(replace (I0 + fin + 1) with (I0 + (fin + 1)) by lia; exact Ha2) E2) as SL2
      | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1; pose proof I as SL2
      | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1;
        pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) ltac:(replace (I0 + fin + 1) with (I0 + (fin + 1)) by lia; exact Ha2) E2) as SL2 ].
      (*      (           ): the 4 runs of this dispatch, each in its own sentences, last first *)
      4: symex_open s6a_segs fastCa 40%nat [false; true; true; true; true]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
      3: symex_open s6a_segs fastCa 40%nat [false; true; true; false]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
      2: symex_open s6a_segs fastCa 40%nat [false; false; true; true]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
      1: symex_open s6a_segs fastCa 40%nat [false; false; false]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    (*      (           ): the 3 all: sentences here, one goal per sentence (12 goals, last first) *)
    12: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    11: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    10: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    9: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    8: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    7: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    6: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    5: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    4: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    3: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    2: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    1: (try side); (try (rewrite ?Z.mod_small by lia; lia)); (guards).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DRFA-LEFT" G end.
    all: assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
           by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    all: assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8))
           by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    all: exists R; split; [exact Hms|].
    all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: symex_reg HR (14%bv : reg) as A14; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23.
    all: split; [rewrite A14; f_equal; lia|].
    all: split; [rewrite A22, Z0, Z1; f_equal; lia|].
    all: split; [rewrite A23; f_equal; apply If6_2.lor_16; lia|].
    all: split; [fr_weak Hfr|].
    (*      (           ): the 2 all: sentences here, one goal per sentence (4 goals, last first) *)
    4: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
    3: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
    2: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
    1: (pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia))); (pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia).
  - clear HM.
    symex_open s6a_segs fastCa 20%nat [true] NoReads
      [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)] NoRegions
      [I0; fin; hold; bits] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite (Hfr 22%bv eq_refl); exact H22|].
    split; [rewrite (Hfr 23%bv eq_refl); exact H23|]. split; [fr_weak Hfr|]. lia.
Qed.

(** DLK: +0x47c .. +0x4b4, the distance-code entry: dmask from 80(sp), the index, both entry bytes' shadow checks
    (shz0), the bits byte *)
Lemma blk_DLKa : forall SV m ob hold bits didx regs,
  KC regs -> MEMIa SV m ob -> In (80, 8%nat, x_dmask X) SV ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  didx = Z.land hold (x_dmask X) -> didx < DCN ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
   /\ KC R /\ getr R 11 = zw (DC + 4 * didx) /\ getr R 10 = zw (code_bits (code_at s (is_distcode s) didx))
   /\ (forall r, reg_in r [6; 10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6a_3 ()) [] "#-dLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2S14Q12O2S15O!sE$mS16g002PS17g002nS18Q!s%1g003SS19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@g0048S1AQ16Q17Q1;!s\%BO1pB1000g004ZQ12!s%%g005hQ!tH$6TS1C!t?$!t7&DO1S1EQ1@O2S1Fg0079S1Gp,2spp,2ZPp,1Sp,2I0p,2P0g008Lp,1sp,1cp,1rO3S1Hg009US1Ip,1s!uf$;0S1Jg00<=S1Kg00=QS1Lp,1Sg00>e!sM%O4S1MQ1JQ1KQ!sC+@@S1N!sF,Of0O:S1Pg00A\g00C3S1Qp,3mem!tp$g00DGS1R!uZ%EYp,1cO1O2S!u&$!u3+P0f7f6f5O:g00G3Q15g00GJS1TQ!wo$Q1T!s+$3g00GjS1U!wa1!vA$VO1S1WO1S1X!vW%Yg00HHS1ZQ!s%7g00HgS1[!sR%\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO4g00IFQ1HO1S1cO4f8O3g00J]S1dQ!x\$K7S1ef3g00L8S1fQ1EQ!tu&C!to&gO1S1hO1S1ig00L[S1jg00M7S1k!sT$iO2dO3O2g00MZS1lf6O1O3Q!t/$Q1ef4Q!s},CQ!su%mO1S1nQ1jQ!sk&n!sk&Q!sf'g00N^S1og00O9S1pg00OUS1qf7!t8$P3S1rf7!s{$!z}$sO2O2Q1oQ1pQ1qf9O2S1tQ1rf9g00POS1u!uN'!z^&vf8O2!s[%dQ12f8g00PlS1wf:Q1cO2O3!sd'QJQ!yR+1S1x!tO$RU!yE-p,2ra!z|/!{H6p,2WBp,1Cf>g00SoQ!z/0!s_%!yp0?f>f=f7O;O>g00UIQ1Qf>Q1O!u>$!}}$yQ1^Q1xg00VLS1zp,1s!tx,2S1{O7g00Wd!t9$2spf?f@Q1YQ1bQ1cg00Xl!tSD@!tU$8O;f7O9g00ZGQ1Qf?g00[IS1|!s]$Q1YO2S1}!s~%O5g00[fS1~!{a$wf>!vm$!s3$!wa$0O2S20i204didxpB0120Q!sT$g00\DS21Q1uQ1vg00\aS22!uF+23!uq$9O1!su-Q1wf?f0O2O2i211z!sv$1!#4P%20!y$+Q1wf2Q!t&'f!sv$4!sv,O2S25O2S26Q1rQ25Q24O!t0-3!s`,!yH$!s],!x{$^=f2f1f0O3f1n20010!s#$12!s-%0pB0000i221n!tn$2i231h!s1$3!ty,26!#6b$pB1122!s+$3f0f?Q!uz'g00_LS27Q1vQ!v6/8Q1r!tw$vO2S29!u,&!sH,!sE&23O2!t0%S2:!s/';!u['!sb$<g00`4S2=g00`PS2>!t9/f1O3!u@'42Ha!u6$4S2?Q2<Q2=!tE'!t4+!u8$4S2@g00a4S2Ap,1S!vZ$;O1S2BO2S2C!s\%p,1S!w6+!s@%D!s4%g00aeS2E!sb$2BO2!t+-!u7$FQ!v/%!#3e%!s%/!~H%2GO1S2HO1S2IO1S2JO1S2KO2S2LQ!vK,K!vE+!xU$!s7$S2M!vP,N!s/'O!ue&!v;&K!v5,!v/'P!v/1M!v/3Q!u%-=O1S2RO2S2S!t\-R!t\3!sH$T!t\,U!s/'V!t\1R!t\5W!t\1T!t\3X!t\%fEO2S2Y!tS+fF!tR1fG!wB5Z!tK/fH!tJ5[!tJ0!sn%H!sn0!sM$\!v/'I!{;,]!v,,!s=,!v30!sT/^!v9,_!s/'`!v90!sT'!ts5a!v?1^!tl3b!tl%g00bES2c!tC,d!wx-c!tq8!sT/e!tq,f!s/'g!x+1c!tq;h!tq1e!tq3i!v_'sO2S2j!vY-s!vS3!sH$k!tZ,l!s/'m!vM1s!tT5n!tT1k!tT3o!{>,!|y%pO2S2q!vD-p!v>3!sH$r!t\,s!s/'t!v81p!t\5u!t\1r!t\3vQ2Ap,2ZP!#3W%w!sP%!s9$O2Q!#3g&Q2E!sL,!{G3xf2g00c]S2yg00d7S2zg00d]S2{Q!#63%O2Q29eS2|O1S2}Q2sf5Q!s3%~Q2lf8!s3%30Q2ff;!s3&1Q2_f>!s3&!#;^&T!|~2U!t],S33fA!sU&4Q2UfD!s3&5Q2NfH!s3&6Q2:!#<4$e>S37g00e^S38O1Q10Q38O1g00fJS39Q12f1O2S3:g00fhS3;Q12!sE$gFS3<g00gjS3=!s;'hUS3>g00i4S3?Q3?g00iTS3@g00j4S3AQ!sQ&Q3>Q!sG$Q!sB%XS3B!t^%kCS3CQ12Q1qO2S3Dg00kfS3Eg00lMS3F!sA$9O2S3GO4g00m0S3HO7S3Ig00mPS3JQ3?O1Q3IO8g00n2!tA,@O2S3Kg00nTf0f2Q!wo$oFS3Lg00ofS3MO2S3NQ1dQ3Lg010Ff0f2O2Q3MO3dg01!#L:%qf1O3O4S3Oi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zU$8!#?\&!x@$!w&$P!zT-8f0!#<<'p,:Hdistbits0O2i297__arith!s~$9i2:7__sat98!s7$:i2;!s7&5!s7$;i2<!s7&3!s7$<i2=!s7&1!s7$=i2>!s7%89!s7$>i2?!s7&7!s7$?i2@!s7&!s{%@i2A!s7&!s{%Ai2B!s7&!s{%Bi2C!s7&2!s7$C!sN'D!s=&4!s7$D!sv'E!s=&6!s7$E!tF'F!s=&!uT%F!tn'G!u8&0!s7$G!u>'H!s=&!tA%H!s+$<i2I!s=&!tA%I!s+$;i2J!s=&!tA%Ji2K!s7&!ul%K!s+$:O3i2L1!sr%LQ1cp,9Hdmask_eqO6f<f3O6!x8&<O2S3Qg011QQ1QfAQ1OQ1xQ1{f=Q1|!s%$Og012_S3RQ1wf?!#Fr%!#6q$vO2S3SO!#Dh/f2Q28Q2;Q2?Q2@Q2CQ2FQ2LQ2OQ2PQ2QQ2SQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2`Q2aQ2bQ2dQ2gQ2hQ2iQ2jQ2mQ2nQ2oQ2qQ2tQ2uQ2vQ2wQ2xQ2}Q2sQ2~Q2lQ30Q2fQ31Q2_Q32Q33Q34Q2UQ35Q2NQ!#3M&Q12Q37Q!#3F013<S3T!sA$9Q12f2O2f!s=$ZS3U!}H$O4Q!#3U%Q3<!~x7Q3IQ!~-+!sH:!#3Y7Q3B!tG$Gg0148S3VQ!#3?%!#O:%2S3WO4Q!#3?$X!t2'g014_S3Y!tY<XO7O8O8Q3KQ3O!xz$!{p%!yR%7!~5%i2M4__x2!s4$MS3Z!#K#,rf1f!#Q2/2O2S3[Q1rf2f3!#9J2!~f%!s+$MS3\f0Q1xfXfKfNO!{'%!}`%:!{1%!{N%!{k%!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s8-D!sJ-E!s\-F!sn-G!t$-!|b&!s+$!|W&!s+$J!s+$!|A&!zrC7!{V,]Q29Q2<!#:q%3S!#:j+^!s/'_!#?X0v!#=z33`!#=z/!sk,!#=z%3a!|517!#E~%S3b!#FF+H!#<F1I!#=}33c!#FF/J!tV5d!#FF5J!#FF33e!}Tu!u:%V!u:2W!#>Z-f!}v,3^fG!#>L%gQ2NfK!s3&hQ2:p-0!zt&!s%7g015CS3iQ38g015cS3jg016OS3k!sG$[O2S3lg0178S3mg017dS3n!}G$lg018MS3o!sm%96S3p!s1&WS3q!}T+rQ!sr&bO2S3sO3O3g01:5S3tO2O2Q!tK$Q3jQ3lQ3mQ!t+'Q3sO3Q!sJ'!#4@$O3O3S3u!#4G&Q!#4B%!s+5!#4C$f9!#4^%7O2S3vO4S3wf9Q!#4x-6O2S3xf9!sY'O4S3yO4f!sF'5O2S3zO4f1!t5F8O2S3{O4f4!su,f3!sS5!si/!s_$9O2S3|!tT1}!s5/!s$%S3~!#6dC!#6B?!#67$!#S%%2S40g01:aS41Q!#6B+42!#7NCY!tIVDQ3E!tO-!s%%:O1S43O1S44!t_%5!tT&g01;HS46!sx7f;O6S47O7S48!#9I`!tb28!#d-&!#V?$49O1S4!tq$;O2!v=+<!tBm8Q!t,%=!t,->!t,mW!s}-?!s}d!#<f&49!s}-@!s}l1D!s}-A!s},!sf>g01;lS4!sq$4!#>c+<OS4C!s4$Wg01=2S4D!s4$!#KP$vO2S4EQ17!#g;+O3S4FO3O3S4G!sM'!#C6&S4HO3S4IQ41Q!t81Q!t3&!sV%yO2S4JQ40!sn%KQ4HO3!uF&O8!s$/!#?X@!#?P$i2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__x5!s4$Pi2Q4__x6!s4$Qi2R4__x!sr%Ri2S4__x!sz%Si2T4__x9!s4$Ti2U4__p!#L,$US4L!#8u@!#jK%2f!vK$MQ1oQ1tf:O2S4NQ1t!s%'r!#kJ&4OQ4O!s[%!#GO$f7Q3Rf8Q!#G6$S4P!#fR-!sG+Q1y!se%QO2S4R!#eG,3!#B'1!s+A!#BI'!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$US4Sf0Q1rf\Q1sO2f\!#Nv'!#\7'!#ZM'!#jL%ZPf[Q1wf]!#Ir%OfRfT!#OL/p,9Hlen!s2&6H!s/&3HS0p,4HZP0O!#CB$9i2V8__sat10!#Lw$V!#Bd,!#DD~!#DDWi2W!#Mv%!#F;$W!s+$VO:g01=US4TQ10Q1BO1S4UQ4U!yK$dQ1AQ4UO1S4Vg01=oS4WQ1QfBQ1l!#Mi'!xx$wf@!vp%!#MY2O1Q1ZQ1[O1O4g01>oQ4Uf0O2S4X!#t-%2g01?QS4Yf0O1g01@NS4ZQ!#p81f>O3S4[O1S4\O3O2i2X2bs!{v$XO2g01AhQ4[O1!#ma+4\!#Bm$4\!#sZ&8!#t4$4]O1S4^O1S4_!#m1$1C7Q1vf@Q2K!#OVM3bQ3cQ3dQ!#E$v!#D^-!#OV'!#OP1!#?W&!#?L+!#7eD4E!#5=%!#5/:Q29f!{4%!#LR~!#LR~!wn~!wnI!#7C%!wt4:!#D=C!#C18!#B793O6S4`!#T6BQ3V!#;<&s!#=J,aO7S4b!#=OG!sk$E!sk&2K!sk+!#;cGU!#:H&of1Q1rf0!tU%2S4cQ1pf1!sw$!#8X3Uf!#`+&[O2f[fSO!#]~$!zQ~!zQeO5!u&$uQ1vf@O2Q2MO2f>Q!$/u<Q1H!#:F+1MQ1Of?O:!#6w&@Q1ef@!$&u&vQ1jO3S4dO2Q1l!sx$!$'G$!sS7UQ!#Hu$e!s[&f!s[$g01C^S4g!s^@:O1!s[&h!t8'ZP!sX@4!sX+i!sX&1S!sW?!#Jk$!#H}$jO1!sd+k!sd$Q1|!v?$g01DjQ1H!#99$S4l!sw>8Q!so0m!so-P0g01F@!so-n!uA>;!sj+o!sj&MO1S4p!sY>=O1S4q!s\&r!s\&OO1S4s!u$>W!t7+t!wa'GUg01H3g01I:Q!#T>%!#v;+3!s9'!u;%u!t&>D!t&+v!t]%!s`'1S4w!$1i-!s['2p!sV&x!u5&vO1S4yO3O2!s$3Q4TQ1F!s%$og01IfS4zQ1Qg01JiS4{p,2fxfB!s~$?!#<d,8!#No&!s++C!sA-!s%+hO1S4|O1S4}O1!s$,S4~!s5/!s9$50!u&%51fGg01KjS52O5Q!tQ'0!tQ7!tW+CQ!sx73!sx&4fGQ52O5!w%&P!w/00!w/-gO1S55!s\&6O2S57!#AM&!#AJ$yfC!vU$!{s3!sk/VO1S58!sk&9O2S5:Q1lQ!#A75CO3!ty$3Q16Q1EO1S5;Q!#p?&M=S5<f0Q3iQ5;!z]-9!x{&!s?&59!s/'6!sQ4j!sQ+7Q5;!#Z\$O3O3S5=O2g01NDS5>O3S5?!u@,!#tP$5!s2$D!s2%A!#Is&i2Y1rpB112Y!yU'i2Z1RpB012ZO2f!sn-BQ!#5/?CQ!#4q%Q!#4l5CQ!#4Y?CQ!#4F>CQ4kO2Q!#3e3CQ4mO2Q!#343CQ!~y$!~q4CQ!~[$!~S4CQ!~@$!}g4CQ!}T$!}G1CQ!}9$!}1:!se/D!v/?D!v/AD!v/@D!v/:D!v/:D!v/:D!v/:D!v/:D!v/7D!v/=!#48-Q4zQ1Q!~[+FQ51fKQ!~o254!s:&!tG&!~6-!}n5GO!}n4!}N<G!}N+5;Q!|'+!{z%Hf!#Rl0!{r-!{m+0!uf,F!xE?G!xEAG!xE@G!xE:G!xE:G!xE:G!xE:G!xE:G!xE7G!xE>!sc/H!uhAH!uh@H!uh:H!uh:H!uh:H!uh:H!uh:H!uh7H!uh;!{,>JQ51fO!{,6O!{,LKO!{,MK!{,>L!{,QJ!w~AK!w~@K!w~:K!w~:K!w~:K!w~:K!w~:K!w~7K!w~<!sa/L!uG@L!uG:L!uG:L!uG:L!uG:L!uG:L!uG7L!uG9!zE>NQ51fS!zE6S!zELO!zENO!zE>P!zEQN!w]@O!w]:O!w]:O!w]:O!w]:O!w]:O!w]7O!w]:!s_/P!u#:P!u#:P!u#:P!u#:P!u#:P!u#7P!u#7!y\>RQ51fW!y\6W!y\LS!y\NS!y\>T!y\QR!w=:S!w=:S!w=:S!w=:S!w=:S!w=7S!w=8!s]/T!te:T!te:T!te:T!te:T!te7T!te5!xz>VQ51f[!xz6[!xzLW!xzNW!xz>X!xzQV!v{:W!v{:W!v{:W!v{:W!v{7W!v{6!s[/X!tK:X!tK:X!tK:X!tK7X!tK3!xF>ZQ51f_!xF6_!xFL[!xFN[!xF>\!xFQZ!va:[!va:[!va:[!va7[!va4!sY/\!t1:\!t1:\!t17\!t11!wj>^Q51fc!wj6c!wjL_!wjN_!wj>`!wjQ^!vG:_!vG:_!vG7_!vG2!sW/`!so:`!so7`!so/!w6>bQ51fg!w66g!w6Lc!w6Nc!w6>d!w6Qb!v,:c!v,7c!v,0!sU/d!sU7d!sU,!vZ>fQ51fk!vZ6k!vZLg!vZNg!vZ>h!vZQf!uk7g!uk,g01Nd!$k\2!$mb8Q!$tM%1P7!$tM'5BQ1S!s?+QP!u7%O2S5C!$ue$fnfmflp,1AffOB!#f&$RjS5DQ1Qfm!$XW$!#dI12G!#d8+EO1S5FO4Q1oQ!sZ+!$fS%!#fO18Q5EO!#du,O1S5G!s`%!$@X$5BO2S5Hg01T7S5IQ1Qfn!uY$Q5BO4!vo%!sT,1SO2S5JQ!sO,P0Q1S!sO55CO2S5K!sO-WBQ5C!sO/!u0&!v0$!u/-4^!tv'LO1S5MO4!sP,LQ1UQ4]O1S5NO4!xP'!#30&!sM%n!v]%!v>1n!v>$!up'5H!tf&o!u`7!uU+o!uU7!uJ+o!uJ=nQ1KQ!u0-nQ1LQ!u$1!|e>kQ51fp!|e6p!|eLl!|eNl!|e>m!|eH!u[%p!w>7q!w>9r!w>@r!w>@r!w>=q!w>2q!w>6!sS+r!ti9s!ti@s!ti@s!ti=r!ti2r!ti3!y#>oQ51ft!y#6t!y#Lp!y#Np!y#>q!y#Nt!w#9v!w#@v!w#@v!w#=u!w#2u!w#4!tS/w!tS@w!tS@w!tS=v!tS2v!tS1!xR>sQ51fx!xR6x!xRLt!xRNt!xR>u!xRI!vi'y!vi@z!vi@z!vi=y!vi2y!vi2!t3/{!t3@{!t3=z!t32z!t3/!wt>wQ51f|!wt6|!wtLx!wtNx!wt>y!wtI!vI'}!vI@~!vI=}!vI2}!vI0!sk-p+01@!sn=~!sn2~!sn,!w7>{Q51p+01A!w:5!s=,!w=G|!w=N|!w=>}!w=I!v2-B!v2<!sD$!v51!s9&!v8+!sQ/C!sQ5C!sQ'!va=!w]$!vd&E!vd9E!vdK!w9$!vgM!sU%!vj<!ub$!#9NL!tx%!uy4F!uy'g01UCS5Og01UdS5Pg01VlS5Q!sN&Gg01X2S5R!tE$g01Y6S5SQ12Q3iQ12!uZ$iQ12!t5%!s1+D!sE'c!s/&!u]9CO3O1!s\&,2spQ37Q1!vE$S5T!$'7&O3g01YSS5U!s0$ZZS5Vg01[]S5WO4S5XO3S5Yg01\aS5Zg01]iS5[Q!%?19!s%dbO1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5!sI$cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5y!%;%%5[Q!sA%zO4S5{Q3iQ5PQ!v5$_1S5|g01`9S5}Q5}!sR$!s|$~g01aAg01bI!s;$tO1S60Q5zO!$Vq$O2S61g01cQS6!$L9+1O2S6!%:<$!$\d'64O2S65!$3o6!s%AC!s%?2J!#NR0!s$ES66!s,%7!wz$[O1Q62Q1qO1O4S68!v5%g01dYQ5>g01ea!sF'!sN/9!v]+Q5|Q61Q!uU%:Q!s}9;!sU,61!vE'!sO+5[Q!wv$6<O4S6=!sR&69Q37Q5P!{Z$6>O3S6?O3S6@O3S6AO3S6Bg01fS!}E'Q!%?X&Q1cfv!%?$$!s4$!$X3%Q1cf0O!$Yq$1!$wSN7Q1vp+01KO2S6C!$nG'p+01LO!$l6/p+01MO2O!$nM06D!$nM-p+01N!$nP36E!$nP4!sP$!st0!sP$F!$nSyp+01Z!uF5[!tP,S6G!$yQ8!$L->!$JMA41Q3G!$PwA!vB$8!x7+f0!x6%!%&_%1cO!%$X$!$Q<~!$Q<eE!zK$uQ1vQ3RQ2Bg01gaS6H!#66$6IO2S6JO2S6KO2g01hAQ1cQ6Kg01hdQ1!%F5'cO2S6L!wl$cQ6!zR$M!#=n$!s<+!t3-!%5B$6NO2S6OO2S6P!t'$iOQ6LQ6M!s+$Pg01j8!s1$LQ2yp-0Q6LO2O3g01j^Q!$a^%r!w@$i2[1!%Hr$[!s9%!#]0$kC!${~$0O2O1i2\1y!sJ$\!sP'cQ1cQ2y!}<%O2Q6KQ6Og01kaS6QQ1!$bt4u!t<$!se'!s19u!sS&!s~$g01lGS6R!ta+ljS6SQ1u!td&4O2i2]1m!sc$]!s+$2!$zD$!tf'vO2Q6JQ6NQ!ta83R!taE3R!ta/Q!t\'Q6SQ3R!tW,!tR0!wj$!sW&!ws%TQ6I!y6%mNQ13!tQ,6HQ6H!tT;3!tC'Hf0O1!t3&[Q1bQ2BQ6TO<OBOBO<O6!#5QM6CQ6DQ6EQ!#3{V7Q1vQ6NO2!%>-+!s4$!#3f$6O!#3\+!%F;%!$~|/6!#5z3!#5w/!se,!#5m$!#5:+6UQ2~Q2sQ30Q2lQ31Q2fQ32Q2_Q34!#5@+]!#5@4^!#5@-VQ35Q2UQ3gQ2NQ3h!#5@E!%-{W!$Yk,!#>W35L!#=M-WO1S6X!$YJ'!$qWC!%0e,!%/T<!tkE!$ps$4EQ1?O3S6Y!$[^&6Z!%07F!uO$rf0Q6XO2Q3PQ1oQ!%/r%Q2k!#;q2!#7z,p,7!%6{$1!s0+0O!$Zy-!$j`~!$j`c!s+$!$jU&4O3O6O8Q4TQ!$jN-4VQ4W!#@K%H!#M-$g01n3S6[Q!#Js$CQ!#Jn:F!#Jy3!#JnBDO3O1Q!#JY-Q5UO3Q5VQ5WO4S6\Q5yO2Q1YO2O1Q1bO4Q!$k>+Q!$k9$Q6[Q6\Q5zO2O3!#3i%XO2eQ!#M'+Q5XQ5{O4eQ5OQ5PQ5YQ68Q6Ag01o7S6]!#C4+!%ed&!#Le0!#DK+!$mJ/!u`%!$mM,S6^!#H='2fAf1f0p,6Hrng_S!s/'L!s/'Dg020MQ1Q!tD%g021lg023Bg024X!%`GZOBS6_!#6L~!#6L-!#CIB!#By73ZQ!%9I%p+01^p+0!wD%TO!%9R~!%9RiS6`!v{~!v{f!$pqB!%/t[4H!#82'!sS?4HQ3VQ4J!$k'&!$q_<!#Dl+!$}2+r!|x,yO2O2!$r%~!$r%~!$r%,3]Q3_Q3`Q!%>F6p!#NZ$S6a!#O$/N!#>F4O!#O$4b!#O$2P!#O$4c!#O$8PO2S6d!#O'2e!#O'}\!uI5]!#@i-!%>^/!#@o/4LQ!%%^%p+01b!%[c$6g!s3%!%%gEp+01a!#7T%c!%%m&p+01Xp+01Z!%%sSS6!%R[%!s+$!#>0~!#>0pC!#>&E!#<:%65O2Q67!#<c$!%%4&!#<h;!#YI&2O3S6i!#<p<68!#<p09Q6@!#LV&qO!#X_&6[!sR$!sz'S6jQ6jO3!ss49O4eS6k!sv-;Q6?Q!#=cFqQ6^!#=4CQ6_Q!#8;~!#8;~!#8;c3D!#8;G!%&r%!#8;Oq!~g,!#81~!#81~!#81J6aQ6bQ6cQ!#6Xv!#60<!%;cA!%KX-!%HpC!%H-D!%FUD!%E[D!%DvD!%DAD!%CdD!%C/IQ4G!%Av,KQ3D!%AR]!s+$N!s+$O!s+$P!s+$Q!s+$!$sR$S!s+$T!s+$U!x&B4MQ!%@Q-!%@G-4PQ1|Q4R!|p$!#sr,!s+G!%?h[Q!#;R~!#;R~!#;RM:!#;R;!#;3?;!#;30=Q6>ft!tEN1O!%?+9!#<v<<!#R`@6=!#<n2!#o1%Q6kg025o!s?%O2O6!s$,g026PS6l!so/!#pE%{Q6BO3O4S6meQ6mg027W!s?$!tD'HQ6\!$}R%!#pH$!s/%!#pZ';!sA48!t&,!#pu'!s$,S6nf0O4Q!t\+H!um$nO4S6oeQ6og028eS6p!#|n%!#|k$!$wq$S6q!$N;3!sD%!%#%%iQ1jO3O2S6rQ1l!ub$!#rC$s!sY<n!sY+t!sY&F!sY%u!sY54dO2S6v!$~b-S6w!sN6fO2S6xQ1lQ67!sL%yQ2=O2S6zO2S6{O2S6|O2fTQ6pQ6sQ6|p+01@!s4$uQ6{f~!s1$wQ6zfp!s1$yQ2=flQ1j!%Z8&!$F_%!tF$6q!t9$!#Z|&D!#Z|;G!#[/3!#Z|BE!#Z|B}Q5~!$&D2!wD$!{7$}Q60!sD4t!sD,5[Q5uO1S6!sj5v!sL-y!sD4x!t0-!~9$1S7!t8'2=!$&w&O2S71eQ71eg029@Q6}p!$%_'1Q12g02:HS7!sN$3!&A:%72Q4qQ5~O4Q3iQ!s=/1iQ60!s=6nQ6!sT7vQ5y!s=54eQ7!sk$7Q73!|%/S74O3S75eQ75Q6p!#BL,OO2S76Q1rQ1OQ2MO2S77!#qO$!sJ'!|V$O2S78!#Mx%HQ2kO2S79O2S7:!sQ3GO2S7;!sQ&G!#NK$7<O2S7=!sQ&!#rf+XO2S7>O2S7?!sm/!yE:FO3O1S7@O2S7AQ1rQ7@Q4_O2S7BO2S7C!tX0!|R$2S7DQ1r!$,a$!uS%EO2S7F!|?%7!tz$!uR$IO2S7JO2Q6pQ76Q77p,4HDC0!#C_0!#IO-!#Ck$!#T^6NO2S7K!#T^/O!#mX+d!#TT17L!#TT2Q!#TT37M!#TT8Q!#|V37N!#DwuV!#Dw$fE!%kN$7O!%I@2!s%;!%j&%!%i|%g02;PS7P!s1%<9S7!#t`$yO2S7R!%ju%5\O2S7SO3S7T!%j[%!sX$Q7RQ3sO3S7U!%jr&!%kM$`O2S7VQ3lO3S7WO3!%k+%!%k&+S7X!%k$D!s+%v!%hs-f9Q3}!%ih$!s9/!%id34O2S7Y!s`3!sG%z!%i{/7ZO4!%kB4!%jg8{!sw3!%jZ+S7[f!sd6y!#7`%!#r8_!%eG-!}T$\!#qoJ!s}?7\!%dH,!}0$]!s}K!%kce8!%Id$7^O1!#t6+47!uJb!%dg14JQ7]!z<%!#t+-7!$4Z$3S7_!vgg!uQ0m!%Qe+7`!s}mh!s}-a!s}l7^!s}-b!s}d!yd+:!s}-c!s}f40!su+d!#OtH!#yg$!xN+S7e!#Ol0!#Op~!#Op=1pQ1qf8O2S7fQ1rf9f7O2S7gQ1oQ1tf;O2S7hQ1rQ1|f3Q4Q!%T?%!#PJ3rf9!&I30!s+S!#PJ[f0Q!#fD$ap!#fV$x!#fLF!#f:%Tp+01Wp!#f?$4HDC1!#fFR!#Q#$!#\e-J!#PU,!%YH~!%YHL4Q6pQ7:Q7J!s/$8Q79!#boM7KQ7LQ7MQ!#>t~!%a/~3IQ4`!#6Q-I!%_ZHS7i!%_]'Q20f1O2Q!&@10!z@%S7j!#mn'c!#BU+bO2S7kO2!s=$p+01YO!%_e~!%_ei!y/~!y/g!#4}>!#Dv0Q3s!#D10aO2Q3l!#D%5!#C~89Q12f3O2f8!s>07Yf8!#BQ,8!#DI25!sC1!&-J-!#CY+!#Bm%!#B}2!ss2{f6!ss=!#CIa45!%h[+!$N4S!s%~Q18Q6WO1!s$~1S7lO1S7m!$8}L!%mgO:O6!#>IF!&1m'!#F]~!#F]%8Q!&32$!#?c'nQ47O7S7o!tIC!#DaD!#D+D!#COD!#BrD!#BE,6Z!#An~2Ui2^4__p!#d-$^!#3zA1pf7Q7mO2Q1of9!$I_$8O!$f'%7ff;O2Q7f!s%&1r!#BK'pQ7pQ1rf8!&[a0!#Af~U!s+$^f0Q6g!#Vr+cO2Q7kp!$%<Ncp!$6&&Yp!$%1V!#:h$!%t3~!%t3d!#Ai$=Q7I!s/$;Q7<!#;`~!#;`bQ7iQ7j!#G1'b!w^$!#?U~!#?U~!#?U~!#?UQQ!#E^W!%~P,4a!%}vO4cQ1rf1Q1sO!%}e=!#E4%!xX~!xXv!|a&?Q7HQ6pQ6LQ7>!$L,+!$LA+!sN&CQ7G!s/$AQ7B!}1~!}1m1r!#h`9a!#h`$qQ4_O2Q7!x,$R!}S~!}S~!}S~!}S~!}S0!#CS:!&1yM4_!#B%,r!#CF,7r!&1DY!&;I$!~Z%4_!~Z?Q7q!y[~!y[v!~-&FQ2=!s/$DQ7E!~-~!~-e1!$]`t!#M}R!&'g-CQ4=!#LBDO1O1S7sO2Q3E!$mK+S7t!#XDM!#FN$Q7sf0O2S7u!#X;1f0!$U]%4Hsp!sH$v!sd$!#4q~!#4qq!#w@?!z$~!z$-!#um,!z$v!#n,'!z182H!yC/wO2!#nF$!#hc,x!#4y+e!$cEHQ1|f0Q7w!#g?%S7y!#4t$!'1@1!yT11O2S7z!ss$!#dh~!#dhf!$-m-!$-o%!#~{%g02<bS7{!$-q%E!$-q;H!$-|3!$-q+7@!$-X=7|Q5sO2S7}!#~W$7}!vu$!$&W0Q7{Q7|Q5tO2S7~!sO&~!$gg%!sO7uO2S80!sO%8!&D7&!sO7vO2S8!$X^%81Q6X!sO;wO2S8!#:^$Q82!#:k'!sO5xO2S83!sO&3!uC'!$/S-O2S84eQ84eg02=fQ7|!$/P&3Q1!sD$5Q1T!$rX%5sQ2MO4Q3iQ!s=0tQ2k!s=6uQ1sO4S86!s@4vQ6XO4S87!s@4wQ4_O4S88!s@4x!tJ&7Q85O1S89O!$8q-8:O2S8;eQ8;Q1jQ2=eQ2=eg02>o!yF&F!yF<I!yQ4!$59BG!$59@Q89O2S8<eQ8<Q6pg02@8S8=!$:\%L!t_&G!t_<J!tj4!t_CH!$6rA8>Q1Tg02A@S8?Q3Lg02BFS8@Q!%3X%UQ4}O1S8AO3S8BQ5>O4S8CO4S8DQ1oQ!u2-!sp$Q!sk$Q8@Q65Q6!'Kp$CQ!%1C%8EO3S8F!sk&GO4S8H!skB:Q67Q!s^%I!s^&JO4S8K!s^B!%15,vO3S8L!sc&MO4S8N!$2m$8OO2S8P!$2c$!$0x%!~>$pQ!'IZ&8AO!$r`$!%0XVPO2S8Q!$2v/QO!$^33RO!$`V28R!$3$2S!$3$38S!$3$8S!$3$38T!$`S}_!uF5`!tP,S8U!#C\j!#Au-!#eCD!#<k2YO2!$Nq,!#<;D7u!vv'|f1!se%!#<1/Q!#BO~!#BOx!zq@8QQ8RQ8SQ!yCw!xsnx!xsI!xm28A!#B>$EQ!$~V'!xsHy!~h%f1!~e,!xs1!#An4!#OZ~!#OZZ!#>9'!$PY$8>Q5yO2S8V!{?&!u\%Q8V!u],O2eg02CLS8WQ8>Q8BO2eQ3Lp-0g02DQS8X!#6i&CO3g02DnS8Y!#72,g02F2S8Z!sL-S8[O4Q!sv&[O2n!'V,&20101eQ8DeQ6pQ8HQ8P!#76,|g02FOS8\!$|X5J!$|X/8]!$R|+S8^!%8m%64O2S8_O2S8`!$Tc$!uf+`Q8E!#8+77!s_,!$q<+!s7$!#5B%!sv%b!#5;&c!s/'d!%2:04!#7\4e!#7\/!sn%f!#7U0g!$s9VTO2S8h!#9a/U!#7A4V!#9a4i!#9a2W!u'5j!#9a8W!#9a4k!#3DRg02FlS8l!xL6_!xL1m!xL/n!vY$!vd'nO2Q8f!s4'!y@7a!sr1o!$yX,8_!v33!#5$$f3!$F{$8pQ2sf6!s3&qQ2lf9!s3&rQ2ff<!s3&sQ2_f?!s3&t!wM,d!wM5e!#;h-ufB!s[&v!#QK%3^Q36Q2NfL!s?&wQ8cfO!s3&x!$HTD1!$&_4!$H9$]O2S8y!$H4&!$H='UQ7V!#DI%!$&mF!s+5vf:!$%U,!s2/3!s>1!$'D0:!$'g/:O2S8z!sd/S8{!s]43{!$'^/:!$'^:!s+/!$'Z%!so+|!t31|!u&2!s^<x!s^1}!tB%S8!'4DD!#]@V!#@W,!s+%7]!'':&!'D/'CQ1VO1!{z$90Q!'+4%91Q4HO3S9!$&3K!tVF!$F_,1!%UC&O3S93!t24IO8S94O!'4JpW!uZ%!$'/&S96!t,`95Q41Q9!$D%'9!$+#Z7n!$,R:<O6O7S9!u}g!$MSK!$+Q~!$+QY!#H{T67!#H{/!s$3S99!$H,ri2_5__x1!#;7$_!s+$!$H<C!'p5'|Q1|f6Q3Rf9!#9W&9:!$ko,2Q8fQ3[!#8>%9;!#9[%1t!$kx$f:f;!$bk%pQ1qf:O2S9<f=O2Q9<!s%,!$-/$!sC$=Q9!#<z'|f:!#@d%!#:`-!s+MS9>!#=X,!$I-X_!s+$U!$Ao'k!$a:$9?!#<k%l!%T|$9@p+01j!sH&O!$IQG!#=c19@!w$+A!#=Y1f<p+01]p!$J\&c!$`^%!$/8R!#HG$9i2`!'48&!#r7$`i2a!s8'!%Y~$a!#H/$!#HA,I!#He,!#Hw$!#I1$!sz%!#IU$!$u2~!$u29!s+$ai2b!u6'!'\<$b!s+$`g02G]S9BQ8^!vg$g02H>!$sS%8_Q1qO3S9CO1S9D!s<&!#B=4K!#B=/9E!#C1,9FQ1|Q3RQ8_Q8\Q9F!#BO%Q2E!s3,!$z;&g02HWS9G!s@'Q8b!#L++2E!tH6L!tH1H!tH/I!#H-$9J!#B`$9J!#Cr/g02I>S9KQ!sN&Q1r!uf&2S9L!tE$!s7$!tE8M!tE1M!tE/N!tE&O!#Ew$9O!$|n$!tE-eS9PQ!sN&Q9C!w3'!#F76N!t71Q!t7/R!u-&q!v]-JKS9SQ!sA'!t&+!u;8O!t&1T!t&/U!sg&U!t&'!x'$!s<&!sw;P!sw1V!}Y2Q12f5Q2yQ2zQ!'m_$!xy&8beO1S9WQ1o!'\I%0!sA&S9X!#NY/8aQ8dQ8eQ8g!#sI5!#M<C\O2S9YQ29Q6V!#5V&Z!#Lo2_!#Lo39[!#Lo8!#JX0!sP$!'c/Y!$@%B!s%-!#IP8^O2!s7'o!s+$rQ8yO3!#Ia2!sC&p!s+$qQ1:!wc$3sO3S9]!sS'V!$kG&QQ!%`;%!$N'%!#gg'!$k619^!#JGL<!#H7,<!#JG0!#HC/<!#J:/<O2!sT/O4!sd%!t%-7Y!sY2;!sY3!sW23|!#Jg/<!#JgF!s+%{!u;3!s=$8z!t=5!#Jq;!tY+x!tG3O4S9_!$XlZ!#GxJ4|O2S9`!#E+&!#F@9>!#F@$!$g9D!s=8g02K1!tuU93Q41!%>l+O6S9!'<CI92!%6c,C!sr&3GO3Q9`O3S9c!#a1,!#JY`!$h[+CQ1<!#6/$d!#Ji'e!t,C!#K3u?O6!$oDg!#Pq'4JQ9dO3S9f!$$#1!#KI~!#KI~!#KI:!#gQ2E!#gQ5!#KI4gO!$lRx_i2c5__x1!'W?$ci2d!s5$!$Qx$d!#K`%B!$R+F!s%/!#Jz&;O2S9hf<O2S9iQ9Cg02K!+5i&9j!#Ce-f8Q3Rf<!#=b'k!#=b,!#CV&f2O2f=O2S9l!#>d'1rf;f9O!%za&<f=!#LJ$3QfA!#^G%|f;Q!&8j$<!#D7$MO2Q9h!s%&!#LV$!tw$mQ9m!#f&$f;!#f%+!#LDF!s+5S9n!s;2!#L\`c!s+$d!#Lh$!s+$^!#Ln'h!+3E&fHQ8_O2fH!#AV%iQ1c!$Ib$g!sN&x!#LwIfIfGfN!#LP'^p+01`!$oMYIS9o!zg$!#nv$!#KW~!#KW?!s+$bi2e2H!%No$ei2f2r!s2%fi2g1q!s1$gi2h2H!#ND$hi2i2H!#L-$ii2j2H!#NJ$j!sg%!s+$L!#oY765O2S9p!#lq09p!yn,O2e!#n\&F!#oT'Q!#oO+GO3Q!#oJ/Q!#oE+GO3S9q!#oE'9q!#oE5H!#oE$KQ8O!#oE-Q8\Q8]!#JQ%r!tm2r!#n`9!#G,/!#mCK8hQ8iQ8jQ!#kmTQ8lQ8m!#I<%!#k,$m!#k;18o!#Mu/!~n&!#xk$8pQ2sQ8qQ2lQ8rQ2fQ8sQ2_Q8tQ8uQ!#io3Q8wQ8cQ!#iaPj!#F=%8yQ7VO3!'vI0!s@+S!#F>'!#i^7!#fI~91!#<12!#dT/!#]mt!#9H$!#9&%!#]dI9:O2Q!#]:'!#[co9?Q!#[IY9A!#6F$!#[%p!s+$`!#4:,!#Zi~!#Zio!s+$!#Z]%Q9B!#3F&Q!#Z@'9EQ!#Yk/E!#Sp&2E!s3,!#=J'9G!s;'!#Yf29!#:_$S9!+G5%9s!~B0Q9K!sI'Q!#Y%19M!s`&t!#XT%t!#XT/Q9P!sI'!#XO/9Q!#3j%!#Wz'Q9S!s<+!#Wu-9T!s:&T!#WH/!s<&!sJ&V!s4+9WQ!#VIg9YQ9ZQ9[Q!#U@~!#U@%!#S],!#OyD!#NeZQ!#MuK1Q41Q!#M\6!#G4|!s+$c!s+$!#FzZ9iQ!#FX'9kQ!#F%,!#D@~!#D@$Q!#BG~!#BGR!s+$!#AX$!+Hr$g!s+$!%_T$i!s+$!#A|E:O2S9u!#@51u!#A|7I!#A|6J!#A|=JO3S9v!#A|+v!#A|5K!#A|$N!$\q%!#?d%^!tZ+8]!&@0$!$BQE!#adCRO2S9w!$/z/SO!$'S3T!#A&2S9x!#b12U!#b14y!#b18U!#b14z!$B]}a!uF+7!+X&+9{!%lvY!%MN@w!$+;/2Q7[!+8eD}!+8[1!%Lb&7Z!%L/M!#~jg!+8/+9|!#VzC!%&jC!+ICD!%o#D!%I9m44!$i|+9}!tiDA!#Z=N!#~>EI!#Y`;!%G,~!%G,97f!#Wb%9f2O3Q7h!|<%f3!#}#/!#|r/Q1|f9Q3Rf:!#X~'~!#~?-!#9^1!s+M!#:0Z!#|z+g!#|z$:0p+01f!s8%!%G:Gwp!#WH$cO2S:1!%GJ%Y!#HO'_!#HJY!%GJ-!%r;~!%r;o!#9?Y9wQ9xQ9yQ!#7iv!#7K[1!#sI3!#r|'9]Q!%^O7!#r<D!#7X%:Q3v!$=K1!sI6!#p=$|!$<jH!s+%{!$>_18!+JD2!$={1z!sV3}!#8yI!#l'D!#8LC!$7Ya!#h_'!#kAS!#9%f!#8L~!#8L2!#qa%GQ4E!#k9C!#Xh~!#XhB7g!$6h'2!#iD$9<f<!#iD'3!#iD%:!#iD,!#8v4|Q9~!#Eq+!#8`~!#8`7!#Y}+!#8Y/!%XpI!#8O'\!#8O2!#hLS!#7S$!&'d~!&'dv!#Lz71O2S:!,-T/!xX&:2!xX,!#M#,L!#M#6M!#M#=MO3S:3!#M#':3!#M#5Ne!$u-,g02L2!sr/!$q#$!su$O2S:4Q8CQ3iQ:4Q8G!s/'J!s/'MQ37Q:4!%xU+S:5O4S:6eQ:6g02M;p,2fxQ1Qg02NGS:7Q5gQ3iQ3LQ5>!s/-7Q3L!sl%S:8!tR$AQ72O1g02OYS:9Q5zO1!s>-Q:9!&B='1S::!sA0:!sO3<O1Q37!s9'!t|/;Q74Q8:Q:5p!$q#-!$oe,KQ!$op2!$oeBI!$oe3S:<Q5U!$of$Q5!+/?&50!,<E&?Q50O2dO3S:=p+01MQ52g02P^Q62Q53O1S:!vK$72Q5[!&x$$!s4,!&0a%!s9+y!sB-]!sP0^!s40_!s4+63!s=-a!sK0b!s4+70!sT'<!s/'!sO-5!st-!&zr%!sB,!sy05b!s40c!s40d!s40e!s40f!s40g!s40h!tL,!tu+~!sF'~!sO-l!s]0m!s40n!s40o!s40p!s40!uU1rO!yt$!yq$3!s$aS:?Q37g02QgS:@!&6/$5x!t<%!${B17mO!${B61UQ18Q7l!{~%A!sJ+!${>'!${,'!$zt7!s|71[Q!so-!s=,!'#J%!sB8\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=85!to95!to95!to95!to95!to95!to95!to:c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=%!%'90!s$c!t4$?Q8B!s/'F!s/'I!s/'LQ37Q8?!#3'+Q37!#<Y%8?O2!#3K$8?!~K%11!s%&72Q12O2S:BQ13O2S:CQ7!s6$DQ1TQ!s4$!s/$B!uU$T!sV%!%#r,O4!&BS,6<!v-%!scB:Q67!s^1!'36&!scF5!sc^5yQ1YO4!&p2$5zO4Q37Q:D!#6V,9S:EQ6nQ2yQ11g02RmS:FQ10!&BE$2S:G!s}$!s9+Q!sU$O4S:HO2Q1dQ:Gg02T6Q1QQ!#?s%MQ:8Q:;g02U7Q50!#>O$g02VCQ12Q:<O2Q:5O5Q!&CR&8Q:HO3dQ3Ng02VcS:IQ16f0O1Q16f1O!+]T$dQ16f2O1!,K2$!#J'$g02WAS:Jf3f2O2Q!s/$!&\_$:K!#H|$!#n3%:J!+Bs$!s/%0O2!sh&6f3O1!+g8$!sV%S:LQ:K!sB&4O1!t$$!$NX+Wk!,L['0!,L[6i2k2b!$86$ki2l2b!$8Q$l!s+$2S:MQ!uR4:LpB112k!s+$l!s+$2S:Nf0Q1?Q51Q1lQ50O1S:O!&^S%50O!&^S&:J!sK%O!s1':OO2O3d!&pA%Lf4f3!u#&L!'Fc-g02XOS:P!%3p%I!%3p;LQ!#C<2!#C1BJ!%3pA:Qg02YTQ:EO1S:R!x:%oQ!+I'&Q5<f0g02ZXg02[`Q74g02\hO2Q:RO2O2Q5>O3S:S!uw$!'G1,K!'G14!u^%]kS:T!#H\%NQ:QQ:EO4!'I[4IQ!#DV$N!'I[2!&DB$!u+$^o!u+&UO!#Gn$`1S:VQ:!t&%g02a8!sG&WO3!'J4%O!'H\/!'K//!wE+J!wE<M!wP4!wECK!wECXQ!w;0!vh5L!vh8Q!vc+OQ:X!vc:J!'M@%O!vc:XQ!vY%Q:VQ:X!ss&!vJ9!'NQ@K!t7&P!'NQ8P!'NQNLO!'NQOL!'NQ@M!'paH!xo1L!xo<!s1-N!xoIM!xoCY!xoCN!xoBQQ:Y!xo:L!w^&Q!xo:Y!xo/Y!ss&!xo3!v90M!v9<P!vD4!v9CN!v9CZQ:Rf1!v951e!#9N$!v?&O!v?BRQ:Z!v?:M!v?&R!v?11!v?'Z!v?/Z!ss&!v?1!|$AO!t/&T!|$9T!|$OP!|$QPO3O1S:[!|'=Q!|'H!xj+O!xj<R!s1,Q!xj3:[!%HG=:Rf3!xN86!xN-R!xNBU!tn&P!tn<S!ty4!zZCQ!zZC\!yh:P!x_&U!x_14!yh'\!yh/\!sP%!yh3!v,57!v,-S!v,BV!v,&Q!v,<T!v84!v,CR!v,C]!v,:Q!v,&V!v,15!v,']!v,/]!sP%!v,0!|mAS!t,&X!|m9X!|mOT!|mQT!#9o@Uf1O2S:^!|mD!xX29!#G=$^!xO>Y!xO&T!xO<W!s1,V!xOIU!xOC_!xO:T!wH&Y!wH18!xO'_!xO/_!sP%!xO1!uQ/Z!uQ&U!uQ<X!u\4!uQCV!uQC`!uQ:U!uQ&Z!uQ19!uQ'`!uQ/`!sP%!uQ-!zxAW!t'&\!zx9\!zxOX!zxQX!#8g$a!z{=Y!#8gH!w|'\!w|&W!w|<Z!s1,Y!w|3:a!#8o>!w`8X!v[&]!v[1<Q!&jB-X!t\<[!tg4!yZCY!yZCb!xz/b!tj%!xz0!u93Y!u9&^!sH$S:c!u<+=Q1l!#j1%d!sH,O3S:e!'Sx'!su%!s[3!uq+Y!uq<\!u|4!uqCZ!uqCfQ:>!uq+f!u$%37Q:@!yv%!uv:Z!uv&!+HX1>Q!uk%!+H[&!zA%ef0O1Q:eQ:MQ!#T9'4Q:d!#T1&3!#T124!#T1+d!#T1/!#6h&!#n^$3!#n^,3O2dO3Q:dO3Q1~Q1@Q:!sQ$!u14\!u1&a!x%&g!u4+@f0!s?,O3i2m1b!wx$mf1Q54f0O6!su5[!su&`!v$1?!~h&!s=%O3g02b;!#3W=]!sm&b!#3W8b!#3WN^!#3WP^!#3W$hO1S:i!#3Z:_!#3ZBf@Q6p!{@'!vr-!u7&a!u7/!,-'N@O:S:j!u@,1ef@Q56O2!uo6]!uo5!sU%9!sU%!uv9]!uv%k!#6O31efB!#C@,^!uy9S:lO2f0Q6pQ:jQ:lg02bU!uWM!zQ$f@Q5=Q3Np+01Lf8O?g02cnS:m!u9+!&{S$55!-4W+55!{X%5;eS:nO2S:o!#3L/\!#3L;_!s1,^!#7u3k!#33<g02dLS:pQ:?Q:n!w2%Q1lQ8mO1S:qf<Q:nO1!~3$@Q:qO2O6!vh&:oQ:qO3Q!uG+A!uG'8!uG-8!uG-rO2S:s!uG0]!uG<`!uR4!uG-h!#:>>!uB%r!uB&:if=Q:r!u:,i!u:/sQ!|,$!'%/,fB!zH$S:t!zK6!%0{$:u!zN4B!zN$S:v!zQ=!+R1%S:wO3S:x!}I1A!zN&!+R:5S:yO2!#5U%1lQ8oO1!s1$dQ1@!#V6$!ts2`!|@'!#5>$g02eP!v]$!sf$!si$Q:u!'D-&@!t:%Q1l!$PXdiO2!$PU/jO!$PU3!'`s3!$PR2l!'fg?!sn+lO!$PO1!$PL|28!u=429!tM,!'>K~!'>K~!'>K~!'>KmKO!$;r6!'>@~!'>@W4R!}l-!s+G!$Lbc2>!&GZ$!s0$!&Q~H2=!$L_$2?!'T<,24p+026!,W1Y!$9/$!$9G,!$;#~!$;#d8Q:tf1O6Q6pQ:xQ:y!#E-&w!#6R1!#7j8`!#V`&!#6Y$!#9I&wO2Q:vf0O6!#7|$f<f1g02emf1Q5=!#>E$f0O5O2i2n2Hr!sd$!-C2$fO4O4i2o3A1!$~P$oi2p3A1!$~-$p!$;6$i2q3Hms!s9$!$~k$Li2r4__rc!s4$!sw%qi2s4Hinv!s4$s!'yW$n211100001012!s/$!#6V%Li2t3Hf!sa%t!sSEu2H!|B%u!sRC!s+$Z!sL'0!sL-12[000i2v1!$eS$vi2w4Hsok!s4$wi2x3Hf!$f@$xi2y3Hv!s3%yi2z5Hpin!uy%zi2{4Hsc!vO%{i2|3Hs!v$%|i2}3ShD!tR$}i2~3Sh!t_%~!t_+0!uY:303ShWpB0130!sSE13ShP!sS$1!ua7!sS123ShI!sS$2!sSE33ShS!sS$3!sSE43ShZ!sS$4!sS=i351apB2135i363K31!sX$6i372K5!s2$7!uhE83K2!s3$38!tfE93K24!sS$9!sSE:3K2!tU%:!sSE;3K26!sS$;!sSE<3K!#8c$3<!sSE=3K19!sS$=!sSE>3K!%9e$3>!sSE?2K!t#%?!sRE@2K!s~%@!x??A3HK'!xA$Ai3B4Hh63!s4$Bi3C4Hcbr!s4$Ci3D6RDbit!|H$3Di3E3Hd!|G$3Ei3F3S8!s3%Fi3G4Hta!}#$3Gi3H5H!-SG&3Hi3I5Hd_eq!s5$Ii3J5Hhold!s5$Ji3K5H!t2%013Ki3L3H23!s3$Li3M3H2!uG%Mi3N3H8!yZ%Ni3O2HM!s2$Oi3P2HK!s2$Pi3Q4reg!ss%!#=C$0i3R4!t/+Ri3S4!tL+Si3T2ob!s2$!#=_$]i3U2SV!s8$Uo").
Qed.

(** DJD: +0x4b4 .. djd_pc op, the distance join: the op byte, the bit drop, the dispatch *)
Lemma blk_DJDa : forall SV m ob didx hold bits regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 10 = zw (code_bits (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> code_bits (code_at s (is_distcode s) didx) <= bits ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
                            (mkst R (djd_pc (code_op (code_at s (is_distcode s) didx))) m s6a_rom)
   /\ KC R
   /\ getr R 22 = zw (hold / 2 ^ code_bits (code_at s (is_distcode s) didx))
   /\ getr R 23 = zw (bits - code_bits (code_at s (is_distcode s) didx))
   /\ getr R 13 = zw (code_op (code_at s (is_distcode s) didx))
   /\ (forall r, reg_in r [10; 13; 15; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits (code_at s (is_distcode s) didx) < 2 ^ (bits - code_bits (code_at s (is_distcode s) didx))
   /\ 0 <= bits - code_bits (code_at s (is_distcode s) didx) < 64.
Proof.
  ltac2:(KReplay.run1z (kr_t_If6a_3 ()) [] "#1}^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1pB1000g004ZQ12!s%%g005hQ!tH$6TS1A!t?$!t7&BO1S1CQ1>O2S1Dg0079S1Ep,2spp,2ZPp,1Sp,2I0p,2P0g008Lp,1sp,1cp,1rO3S1Fg009US1Gp,1s!uf$;0S1Hg00<=S1Ig00=QS1Jp,1Sg00>e!sM%O4S1KQ1HQ1IQ!sC+@@S1L!sF,Mf0O:S1Ng00A\g00C3S1Op,3mem!tp$g00DG!uW%EYp,1cO1O2!u,/P0f7f6f5O:g00N^S1Pg00O9S1Qg00OUS1Rf5O2g00P3S1Sf5g00QJQ!tQ+1S1TO2!sG$J]S1UQ!w@$K7S1Vf3g00L8S1WQ1Cg00GjS1XQ1AQ!vp%YO1S1Zg00L[S1[g00M7S1\Q1CQ1ZO2dO3!s{$MZS1]g00[IS1^Q1Mg012_S1_Q1XQ!xq%`f6O!y\$O3Q!tN$Q1Vf4Q!tD$!sL$6!t?&aO1S1bQ1[Q!t5&b!t5&Q1]g01@NS1cg00VLS1dp,1s!u[+f7O3O1!t/15!t/1!uC$eO1S1f!t/-f!t/$S1g!t2$f7!si16!si-A!si&hO1S1i!si-i!si&j!si0PQ1QQ1Rf8O2S1kQ1Sf8!sm$!{f$lO2O2S1m!sM,:O2S1nQ1Sf:g00POS1o!u/'!{J&pf9!vc$2!sX$cQ!ux3<O3O1f:!wY$RU!yv-p,2ra!{U/!{y6p,2WBp,1Cf?g00SoQ!z`0!s_%!zO0@f?f>f8O;O>g00UIQ1Of?Q1MQ1`g00HHS1qQ!s%'g00HgS1r!u>%sO1S1tO1S1uQ1T!u=3O2S1vO7!uT4>O3!|1$2g8Q1OfA!t9$TQ1vf?Q!z4$Q1_Q1`f?O2O2f1f9g00c]S1wQ12!ss4?O3S1xO2!xW$2f0Q1xO3S1yeQ1yg00_LS1zQ1pg00\aS1{!th,|Q1SQ1RQ1pO2S1}!x&%Q!sH,!sE'oQ1p!s=-S1~O2!#5&$S20!s/'1!se'pO2S22g00`4S23g00`PS24!si/f1O3pB0000i202HapB0120S25Q22Q23!so'!t4+pB1!sF$6g00a4S27p,1S!yf$9O1S28O2S29!s\%p,1S!yj&RQ!s@%:!s4%g00aeS2;!sb$28O2!t+-!u7$<Q!vE$!|+'!s%/!zr$O1S2=O1S2>O1S2?O1S2@O2S2AQ!vY+2@!vS2!sH%B!vM,C!s/'D!ub&!v8%2@!v2,!v+'E!v+0!sk,!v+'F!t~-;O1S2GO2S2H!t\-G!t\3!sH$I!t\,J!s/'K!t\1G!t\5L!t\1I!t\3M!t\%fEO2!tP+fF!tO1fG!w<3!tE/fH!tD3!x}1!sh$H!sh0120!u{'G!z\+2N!uy,!s=,!{21!sT-O!v,,P!s/'Q!v,0!sT'!v35R!v31O!v33SQ!}0'bES2T!tC,U!wl-T!tq8!sT/V!tq,W!s/'X!wx1T!tq;Y!tq1V!tq3Z!v_'lO2S2[!vY-l!vS3!sH$\!tZ,]!s/'^!vM1l!tT5_!tT1\!tT3`!{2,!|m%aO2S2b!vD-a!v>3!sH$c!t\,d!s/'e!v81a!t\5f!t\1c!t\3gQ27p,2ZP!#3H%h!sP%!s9$O2Q!#3X&Q2;!sL,!#3T2if2Q1wg00d7g00d]Q!#5q%!|,$eS2jO1S2kQ2df5Q!s3%lQ2]f8!s3&mQ2Wf;!s3&nQ2Pf>!s3&o!|j&T!|j2U!tR,fA!sR&pQ2JfD!s3&qQ2CfH!s3&rQ20!#E_'e>S2sg00e^S2tO1Q10Q2tO1g013<S2u!sK%fJS2vQ12f2O2f!sB$ZS2wQ12O1O4S2xg00fhS2y!s8$g00j4S2zg00gjS2{!s;'hUS2|g00i4S2}Q2}g00iTS2~g00jXS30!t9$1;lS31!tD%lMS3!#GX$7O2S33g01<OS34!sD%kCS35!sD$`O2S36Q!sR&!#?M%2S37O3O3S38g01:aS39Q38O4g00m0S3:O7g00n2Q!tn&Q2~O2S3;g00nTf0!x/'oFS3<g00ofS3=O2S3>Q1UQ3<g010Ff0f2O2Q3=O3dg01!#IT%Rf1O3O4S3?i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zh$4i254__x2!s4$5!#JY&U!s+$^f0!#>b%1O2O2S3@Q3@O3!{%$4!s+$5f0f[Q1MO2i267__arith!t5$6i277__sat82!s7$7i28!s7%79!s7$8i29!s7&7!s7$9i2:!s7&5!s7$:i2;!s7&3!s7$;i2<!s7&1!s7$<i2=!s7%6!s{%=i2>!s7&!s{%>i2?!s7&!s{%?i2@!s7&6!s7$@!sN'A!s=&8!s7$A!sv'B!t@&0!s7$B!tF'C!s=&!uT%C!tn'D!s=&4!s7$D!u>'E!s=&!tA%E!s+$9i2F!s=&!tA%F!s+$8i2G!vX&!tA%Gi2H!s7&!ul%H!s+$7i2I8heq_here!s8$IO:g01=US3AQ10Q1@O1S3BQ3BQ1P!xB$?Q3BO1S3Cg01=oS3DQ1OfBQ1]!#D?/@!#K@$Q1qQ1rO1O4g01>oQ3Bf0O2S3E!#Ie%2g01?QS3Ff0O1g02hDS3G!#Dg3@O3O1O3O2i2J2bs!y}$JO2g02i\f1O1!#IF'Q3Gf1!#:A&!s2%!#IE&6Q1<O1O1S3HO1S3I!#NY$1Ahf2!sg/1cf2!#;&'!s2$Q!sR+C7Q1pf@Q2@Q!#F_8BO3S3J!#F_'3Q3JO3S3KeS3LQ3KQ1|Q21Q25Q26Q29Q2<Q2AQ2DQ2EQ2FQ2HQ2KQ2LQ!#@2'HO2S3M!#@5+I!#6I1J!#7u33N!#@8/K!#9J33O!#@;5KO2S3P!#9T13QQ2NQ2QQ2RQ2SQ2UQ2XQ2YQ2ZQ2[Q2^Q2_Q2`Q2bQ2eQ2fQ2gQ2hQ2iQ2kQ2dQ2lQ2]Q2mQ2WQ2nQ2PQ!#8`'W!u=2X!u=,S3RQ2pQ2JQ2qQ2CQ!#8N$2sQ!#8>-Q!#7u%Q!#7k%Q2z!#5q+|Q2}!s%$~Q30Q12Q!#6w%RO2S3Sg0148S3T!s<'pO2S3UO4Q3:O7Q3;Q3?!{l$!|2%!}M%3Q1}f!|T%6S3V!|F%!|t%!}9%!}V%!s+$;!s+$<!s+$=!s+$>!s+$!s|%@!s8-A!sJ-B!s\-C!sn-D!t$-!~M&!s+$!~B&!s+$G!s+$!~+&!s+$IQ!z+S3MQ3NQ3OQ!xbw!x@7p-!wa$!xF4vQ12f1O2S3WQ!#=8+gFS3X!xP7g014_S3Y!sB:;HS3Z!sB7f3O6S3[!yNB3Q!y>,lO2S3\!y>&S3]O7S3^g00mPS3_Q2}!zCD3g00kfS3`!sx&2@O2!su&O8!z7;!#<L&K4__p!#<Z$K!vY&1Pf1Q1Sf0Q!#W|%3aQ1Qf1!t#$!}~-!#<Q$Kf0!}2&\O2f\fSO!#;R$6!yM-!{3~!{3_O5!u0$oQ1pf@O2Q2BO2g02jifBQ1cf4O1!#739CO3S3b!#73'4Q3bO3S3ceS3dQ3c!#73SIO2S3e!#73+J!#4t'!#69/000S3f!#7+/L!#7+4g!#7+5LO2S3h!#7+2i!#7+zX!#7+1Y!#7+-j!}j<!s%7g015CS3kQ2tg0178S3lg017dS3m!sD%6OS3n!sR$q!s%1uO1S3oO1S3pO1S3qO1S3rO1S3sO2Q!sd$Q!s_%3qO2S3t!s4&1rO2S3uO3S3vO3g01:5S3wO!#3X'O3!#3Z+u!|}$!s+5!#9:$f8!s6'vQ12f8O2S3xf8!sE'O4O4f3!s4,!sU,!s[-4O2S3y!s[/!s|25O2S3z!s|1O4f1!tY2!ti<!sq-7O2S3{f6!sq,S3|!t$3O4!#;a'!#678!#4[A!#Kc'6Q1aO1S3}!#Kk$~Q!#4n'!#B4+!s%~!s%f3H!#^Q$!s$KS40!sKE!s$=S4!s,&2O1S43!#82'S44Q!#8w&!wY:!#:e8!wpBS!wX$3!t4+5!#:rG~!sV+6O7!tf~!y^%!#b|'8O1S47O1S48!yf$49!tV+:Q!#=@9:O!tqF!tZMh!wX-;!s}me!s}-<!s}m6Q!vM%=!t,->!t,dT!t,'8!s}-?!s}m!#hV%!t&,@!t&,!yb9!zuHg01=2S4A!s7$UQ1=O3S4B!t3+CO7O8!s$1!#B5@!#WS$i2L4__x!s:%Li2M4__x!sB%Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$Q!#C/0!s%8Qf7Q43O2!#t8+!{w$DQ1Sf1f8!#_e$PQ1kf:O2Q1k!s%'S!#u2&4EQ4E!sI%!#u;$2\!#Os2!s+J!#Y}'!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!#D|+Sf]!#eQ%oQ1pf]O2f]!#pG'!#hY'!#fo'!#tq%ZPf^fLfSfTp,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0O!#E9$!#F/~!#F/iQ!#E5R3eQ3fQ3gQ!#Crv!#CPO3kQ2tQ3l!#BX0rO2S4F!s:1pO2S4GQ3uO3S4HO3Q!#B\FvQ12f3O2f7!s>03yf7!#Aq,!sC'3z!s=/!#AgG!sa+|!sa3!#AHD!#4I<!#:899!#:8d3Q3`Q!#;L'!#<wY4:!t4A49Q3TQ!#Qs'!t6E!#;_D!#;&D!#:ED!#9hD!#9-G3]O7S4I!#8IV!#8A$!#89$!#81$!#8%$!#7y$!#7kB!#7^&0O2S4Jf7O2Q1Qf1!s/%m!#7Y+!#7O%m!#7@~!#7:'Q1cfPO!#c9$!#75H!sX&fMfR!#7:T!#6P$!#VC~!#VCj4!#h<&2l7S4Kg02m=S4L!#VB'O3g02FOS4MfB!#y=&!s?%2O2!sC$8eS4N!#T^%4MfC!sL,5!#FK$OO2S4PO2S4QQ1SQ4P!sH%g00\DS4R!t9%5!sx&2S4Sg02mifCQ4O!#Wh9DO3S4T!#Wh'5Q4TO3S4UeS4VQ4U!#WhSJO2S4W!#Wh+K!#Wh+h!#Wh14!#}M/fM!#Wh34Y!#Wh5MO!$%'1S4Z!#:q-g02FlS4[fO!v\,A!v\%\O2S4]!tg&OO2!s~/Q1cfB!vW%!wG,Q!sB,C!vs'!u91^!#<0/!#}N%cfD!t?%_!$#$,cfE!$$f31cfF!s~%!s|1`!$#&0cfG!$$\54a!v<5!sR&!vA5b!#=tP!u&+M!u&7N!t0/S4cQ2nQ2Wf?!#|=$4dQ2PfB!s3&e!w5&]!#[P1^!sh/ffE!sU&gQ2JQ2rQ2CfL!s9&h!#fJ<!#f@+!#<`U[!#:D,45!#7uGKS4i!#dJ'Q4Jf1O2Q4D!#6K3KS4j!#F>$c!ue&bO2S4kO2fcfX!#dF&i2R!#v+%!#x?$R!#3T,G!#3x,!#42$!#5:~!#5:Ei2S!t{&!u4%Si2T!s7&!#y8$T!s+$!u:%I!{p,5O1Q!#3PR4WQ4XQ4YQ!~81Q4]Q!}#24_Q4`Q4aQ!{GS!zs'Q!zl$Q4eQ4fQ!z<-Q!z5$Q!#q@%!w`~!w`e!s+$S!s+$!wJ1!w=~!w=~Q20Q4iQ!|O&Q1cfU!#?S%S4l!s5&fR!#mr/!we~!we}O4O4g02nJfC!#=M'!wy~!wy~!wy$!#F0$!#vk3x!#7G\!#bCF7!#K7'S4m!#7t+m!#HkH!#H5+4JQ1Sf0!$2]$!s7$!#Xt%!#>10!$2l,Q4k!#7r-!xH-!#3,~!#3,~!#3,~!#3,w!#MN+!z5o!#T894!#T8i!zq+S4n!#Q1E4n!#bQ$!#PzK!#P\-PQ4Jf2!#PC&2!#a@-2O2S4oQ1Qf2f3!#`c5!#O}0Kf0Q4lfb!#6}'fWO!#@B$!#7#~!#7#~12IO5O4!vB$QQ4SO2fAQ!$aM<Q1F!#R>+1KQ1MfBO:!$9d&>Q1VfC!$[V&pQ1[O3S4pO2Q1]!sx$!$[='!sS4XQ47O1!sX&qO!$]c%C^S4r!s[?!#t%%!$ST&S4sO1S4t!sp+u!tJ'ZP!tJ@8!sX+v!sX&1S!tF@AQ1AQ!t<%wO1!sd+x!sd$Q1^!vQ$g01DjQ1!#LI$1S4y!u?@!so0z!so-P0g01F@!so-{!th@4tO1S4|!sr+}!sr&KO1S4~!tRAtO1S50!sa'51!sa&MO1S52!sa=3}!sY+!$bh'GUg01H3g01I:g019WS54!wn$!$S0+3Q!s9&!uM$55!tj>B!t/+6!tb%!s`'1S57!$bn-!s['2a!sV&8!u:&pO1S59O!~D$!s$1Q3AQ1D!s%$Pg01IfS5:Q1Og01JiS5;p,2fxfE!s~$=!#|{6!$Zt-!#{^4e!#zL%5!$@a$5=!#z`,5>O!#zo-5?!u&&@fJg01KjS5AO5Q!tQ'0g02oXS5BQ3Gf9O1O1fJQ5AO!vV'N!v\00!v\'f!s{&CO2S5DQ1]Q4MfG!#Q}+9!#Q}$S5E!{Y4!sj+i!sj&FO2S5G!sj$RfF!sd+S5H!sb=X!{A$S5I!sj&JO2S5KQ1]!u=+!s`&4Q1CO1S5LQ!$Lz&M=S5Mf0Q3kQ5L!sv'b!sn&N!s=&5J!sF1XQ2=!yD&!sH'C!s/'FQ2sQ5LO1O3!s$%S5OO3S5PO2g01NDS5QO3S5R!u=,!$;&$5SQ1VfGf1O2O3!#8l$i2U1rpB112U!u4$!$El&5E!#U9$5E!w%&5H!y}&!sI,H!sI&H!$8`%!s$1i2V1RpB012VO2fB!tZ,EQ!#6L?FQ!#69%Q!#645FQ!#5d?FQ!#5Q>FQ4xO2Q!#4p3FQ4zO2Q!#4?3FQ4}O2Q!#3t3FQ51O2Q!#3Q3FQ53O2Q!~`4FQ!~M$!~@1FQ!~2$!~&:!se/G!v/?G!v/AG!v/@G!v/:G!v/:G!v/:G!v/:G!v/:G!v/7G!v/=!#51-Q5:Q1O!#3T'IQ5@fNQ!#3h0Q!#3c$=O1O1!sC&!tP&!#3c,!#3K'K!#3K+=!#3K&T!vJ1!#33'J!sL+S5U!sJ2!~k'=!~k,5LQ!}<+!}3%K!}3/!}-7!$]S%5T!}-'U!y%-!sI%U!sI&U!}-8!}%+0!vz,I!yY?J!yYAJ!yY@J!yY:J!yY:J!yY:J!yY:J!yY:J!yY7J!yY>!sc/K!uhAK!uh@K!uh:K!uh:K!uh:K!uh:K!uh:K!uh7K!uh;!|A>MQ5@fR!|A9A!|A$R!|ACOQ4\O2S5V!|5:NQ!#kn'5W!|5:A!|5?O!|5CV!{j&V!|5'W!xV-!sI%!$UK%5W!|5LM!y-AN!y-@N!y-:N!y-:N!y-:N!y-:N!y-:N!y-7N!y-<!sa/O!uG@O!uG:O!uG:O!uG:O!uG:O!uG:O!uG7O!uG9!{M>QQ5@fV!{M9E!{M$V!{MCS!#8h+E!#8h&X!{Y:!#rs+S5Y!{Y:E!{Y?S!{YC!$MU%5X!{Y'Y!xA-!sI%Y!sI&Y!{YLQ!xq@R!xq:R!xq:R!xq:R!xq:R!xq:R!xq7R!xq:!s_/S!u#:S!u#:S!u#:S!u#:S!u#:S!u#7S!u#7!zp>UQ5@fZ!zp9I!zp$Z!zpCW!zp,I!zp'Z!zp:V!sL+S5[!zp:I!zp?W!zpCZ!zM&Z!zp'[O!zp3[!sI&[!zpLU!xQ:V!xQ:V!xQ:V!xQ:V!xQ:V!xQ7V!xQ8!s]/W!te:W!te:W!te:W!te:W!te7W!te5!z6>YQ5@f^!z69M!z6$^!z6C[!z6,M!z6'\!z6:Z!sL+S5]!z6:M!z6?[!z6C\!yk&\!z6']O!z63!$$P%5]!z6LY!x7:Z!x7:Z!x7:Z!x7:Z!x77Z!x76!s[/[!tK:[!tK:[!tK:[!tK7[!tK3!yZ>]Q5@fb!yZ9Q!yZ$b!yZC_!yZ,Q!yZ'^!yZ:^!sL+S5_!yZ:Q!yZ?_!yZC^!y7&^!yZ'_!yZ4_!sI&_!yZL]!wu:^!wu:^!wu:^!wu7^!wu4!sY/_!t1:_!t1:_!t17_!t11!x~>aQ5@ff!x~9U!x~$f!x~Cc!x~,U!x~'`!x~:!#o3&O2S5a!x~:U!x~?c!x~C`!x[&`!x~'a!x~4!%6G%5a!x~La!w[:b!w[:b!w[7b!w[2!sW/c!so:c!so7c!so/!xJ>eQ5@fj!xJ9Y!xJ$j!xJCg!xJ,Y!xJ'b!xJ:f!sL+S5c!xJ:Y!xJ?g!xJCb!x#&b!xJ'c!xJ4c!sI&c!xJLe!wA:f!wA7f!wA0!sU/g!sU7g!sU,!wn>iQ5@fn!wn9]!wn$n!wnCk!wn,]!wn'd!wn:j!sL+S5e!wn:]!wn?k!wnCd!wK&d!wn'e!wn4e!sI&e!wnLi!w#7j!w#,g030nS5fg00PlS5gQ3Gf_O!%1\$:O1S5hO2S5iQ1RO2g031PS5j!so$2Q!s<%3g0323S5k!s6&2O2Q5kQ!sp%`O1Q5hO!%+]$Q3<Q!sc,!sF$a!sF-!xZ?pQ5@fu!x=$S5l!x]-3<Q1>g032PS5m!%3@$!#r`:!#rf'!s+$!#rA-!s$/S5n!#ny%o!t'%Q5m!uF,dO1!$`3%RO2S5p!t>6!#si1!#s{-AQ!#sf$!tH;q!tH&r!s{:AQ!#t:2s!sX&tn010!s#$20000S5u!s701!vZ&!{q>r!{q,d!{q'v!{q:q!sL+S5w!{q:d!tq$!{q:r!{qCv!{N&v!{q'w!{q4w!sI&w!{q6S5x!{t-1!z10b!z1/S5yQ5f!s@&c!xK&S5z!zn%!zk,!s7$3!xv$z!{K+p!{76e!y7-!{7?tQ5@fy!{7&{!{73Q5mQ3=O1Q!zC-!{C$5rQ!xZ3!xW2y!xWCv!xW,h!xW'|!xW:u!sL+S5}!xW:h!xW?v!xWC|!x4&|!xW'}!xW4}!sI&}!xW8~!xW<f!wQ/S60g01UCS61g01UdS62g01VlS63Q1Ofxg01X2S64fsg01Y6S65Q!$f>$12Q1M!s/%fv!s7'cfgO1!s;&u!s-&t!sC&3G!sC$2sQ12O!#za'O3O3g01YSS66!s0$ZZS67g01[]S68O4S69O3S6:g01\ag01`9g01]iS6;!%'i3!s%X3sO1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1g032ng01cQS6SQ1`O1Q!uH%6RO1S6T!z?&6UQ1R!tx$r!sH+!s%+6TO1S6VO1S6WO1S6XO1S6YO1S6ZO4S6[Q3kQ!x<$dYS6\Q5Qg01eaS6]g01bIS6^Q6ZQ6SQ5!{/%6_Q6SQ1RO1O4S6`!sd%Q!s_$Q6]Q!sU+1l!sU%a!sU/bQ2sQ6!xF$S6cO3S6dg00[fS6e!y/$!%H?,v!uP%f!y&$AQ!%I%-3CQ!%Ht$zQ1]!%G:$!%Hd&Q!%HX+Q!%HS$Q3Gfi!y_$!{O%JO2i2W1z!s3$WffQ1^Q6f!#=6&46S6gQ6fO1O6!tE<yQ1]Q1^g01n3S6hQ64ftQ!{X8w!{X,h!{X+v!{`1!~c&!{X7Q66O3Q67Q!{I%iQ6UO2S6j!#<,$6k!upB6hQ6iQ6ZO2!ut/eQ!}j&Q69Q6[O4eS6lQ61!x5$:Q6`Q6cf!$b~%!si$9Q6_O!s1+!x;&2S6mO3!sr1`!sr$n!sr-!x^+!#B1%!sl+aO2Q6mO3S6o!sj1bO4eg025oS6p!sl%O2S6qO6O6O6g026PS6r!sU+!z;&[Q6dO3O4S6seQ6sg027WS6t!sB$!t&$yQ6iO3S6u!sX'b!s/'!{#+[!zY/vO3S6wO3S6xf0O4Q!tA%y!vm$xO4S6yeQ6yQ4N!#7T%1Vfu!$0i&Z!#?:$6zO2S6{Q!%PV1x!{=%!#9$1!sf$5NO2S6}!sX$c!zr$!tZ$~!sM3CO2S70Q1]fw!sH$71!sH3FO2S72Q1]fv!sH%3Q23O2S74O2S75O2fqQ4NQ6~Q75fpQ4NQ71Q74fo!s1$3Q23fnQ1[!$tY'!t,+!uF%!{Y%u!{Y9x!{Y,i!{Y+w!{a1!}J&!{Y7S76!{\177!{\$!vN1!vD%6hQ77Q6;Q6VO1S78!sL3!vC$!sL-WO1S79!sL42!sL1XO1S7:!sL&2!#_?'S7;eQ7;eg029@S7<Q77!}x&!%^p$2:HS7=O2S7>g00GJS7?Q12Q7=Q1ZQ6UO4Q3kQ7>Q!s=,bQ78!s=6fQ79!s=6iQ7:O4Q2sQ7>!vQ,S7@O3S7AeS7BQ7A!zP$!#>8&1MO2S7CQ1SQ1MQ2BO2S7DO2S7E!#?&-fyO2S7FQ1Sfy!#@i&!$CC$6Q2=O1O1S7GO1S7HO2S7IO2S7JO2S7K!#?o/1cfj!~t$7L!t>$!s5$!$Z$$7!tU$N!tB0xO2S7OQ1SfxQ2\O2S7PO2S7Q!sK0wO2S7RQ1Sf!#Ez$S7SO2S7T!tG03G!tG'UQ!%Xr$!tG,VO2S7W!{a&XO2S7YO2S7ZO2S7[O2S7\!{V$CQ7Dp,4HDC0!$o_9yO3S7]O!$o_&jQ7]O3S7^eS7_Q7^!$Ro0!$Ri-9Q!%u4'4Rf}Q1cfp!t|%`O2S7a!$lb+4Rf~Q1cfq!sE%!#Vr%!$jh'4Rp+01@Q1cfr!sH%cO!$ly27d!$ly/!sY%AQ1cf!%o5$7e!$m-37f!$m-57eO!$m&27g!$qu4p+01!yj$h!u<+p+01CO2S7i!u3/p+01D!t|5j!t|/p+01E!tm5k!tm5!sP$!to5l!$V^0[p+01!$CF,x!ux%mO2S7n!t{,GO!$r73y!sP%o!s@+4Mp+01I!sH,z!sH%p!uI5q!$r@8{!sW%r!$r@/|O1!xR21cf!%En$7s!t#3t!$rC2~!$rC57u!$rC8~!s{%v!vQ3w!$rFX!wG%!u35p+0!$N<$S7x!t9'S7y!$Z<2!wB+U!sh1p+01V!vq,S7z!$Zd+!|1'p+01W!t9&J!t9%{!|78X!sK&K!sK%|!s~/}Q4hQ2CfO!$s:$7~!$[e$!s%%Q12!s%E!%3]0g02;PS80!s1%<9!sK$`O2S81Q4FO3S8!%O`&!sJ$Q81Q3tO3Q4HO3S83!%3r3S84!%OSD!%2u${f<!%3o,!s2/!%OI,S85f<!sj7!%3k%4!%4w%<O2S86!sn2<!%5H59O2S87f5!tI9S88O4O4S89f1!tD><!sy0;O2S8:!sm1;!tM43x!sH1<!s51=O4f!t5<!t;-:O2S8>!%Q%-!sn1?O4S8@O4S8A!%6eE!%G:bAQ!%QD%8!%D&'8C!$`|'!%E|L6Q4|O1!%E|+8DO8S8E!%7'Y8C!$cc:>O6S8FO7S8G!$ci_8B!%J70!%MY$8H!u6+I!%96\!u1:?O6S8JO7S8K!t&Z!xEF!u8-L!tW;@O6S8MO7S8N!tW}!yv+4!$Jp$8O!%=-&!w^AO!yk-!}N$P!%<XK!tdA1!s+$3Q34!s/$6Q8PO3O3Q3TQ!%Lt+5Q2?!#5\$Q!%?,I!%=u~!%=uY!$t=E!uU+!%>$2!s$%S8R!%>3kQi2X4__x9!s4$Xi2Y5__x1!#>u$Yi2Z!s5$!%kU$Zi2[!s5$!#V,$[!s+$Ki2\4__p!s:%\i2]4__p!tU%]!#<%P1n!#=D$!#9d$S!#=&%8T!#Il+!z1$Uf=O2S8VQ1Qf<!#7W$W!sI,!sb$Xf@O2S8YQ1PQ8XfBO2S8Z!s3%Q1Sf<f;O2!#>Z%^f6!#T+%<!s:$2BO2Q8X!s%'SQ8S!sY$!&=B0!s+e!%Q@TX!s+$Y!s+$Z!s+$[!s+$K!s+$\!s+$]S8[f0Q1Sp+01!$:w$S8\!s6&\!#B'+[O2S8]O2S8^!#NQ$p+01N!#M3&8_!#C?/N!#3%$`!s5,!st$!sn$p+01]Q1T!%B]HMf8p+01Kp+01Pp+01Qp+0!#Cx$W!#M|$1!%BuRKS8a!{`$6i2^!%2g%!$qa$^!$q[,!$sY~!$sYoi2_!u;&!$uh$_!s+$!uA%IO4Q4NQ7KQ7[!s/$FQ7JQ!#Pt5!$|e37aQ7dQ7fQ!#Nj17hQ7jQ7kQ!#M917nQ!#Kv17rQ7tQ7uQ!#J8R!#I[4!#I3-7}fK!#H9$8bQ2CQ7~!%1,0!yu'O2!s0$!y?$!%%a/^!v[-!$y-~!$y-t!xH0S8c!x76!#P3$7HO2S8d!#P/+7H!#LF'7!&In+8e!s/'!%w7/Q7!&HP3S8!%w807!&In28h!yZ6!t[&cO2S8i!t[-e!#M{7BQ1cft!#3?$jO2S8k!#Qm18l!#W75CQ1cfu!s\%m!u,5n!#Qz58m!#UF38o!#W78DO2S8p!#W7/EO2S8q!#Py2F!#Tl38r!#W72!&Md48s!#W78G!to5t!#W75IQ7pO2S8u!tl,I!#W$4!#V,$8v!#W$1!$go,|!sH%wO2S8xO2S8y!u@1z!#W-8!#K-%{!#W-/~!#Ty9@O1!vA5|!#W-1p+01A!#W158}!#W17!sU&O2S8!&Uz290!#W4\G!u9:H!u9/S91!#W1;WO2S9!#W43!&7,-93!#W48Y!t9&L!t9%!|46Z!sH&!$L#%!sx,4Q!#5f'8efR!#5y$95!#W4-!#W7XQ!#Vo'3t!s/&4G!#V{,u!#se'!#Vw196!#Vw1!#Tr98<f<Q8;O4S97!#V+/2Q8@O4S98!#S>D!#QPD!#PnD!#P1D!#OOD!#N@[!#OA9AO6S99!%?7G!x+%AQ1:!{y$9:!#M~n8P!#M~+9:O3S9;O!#K?0!t3a!#RJ$P!#Nb~!#Nb~!#NbG!#QL-7GO1O3!#Nr?O8S9<!#Ntl!s+$X!s+$Y!s+$Z!s+$!#NQ%!s+$\!s+$]i2`4__p!t&%`!#3DS8TQ8VQ8WQ8YQ8ZQ1PfDQ1Sf5!#MD%!#MX$<!#MX%=O2S9!s'$>!#M^$!#NQ$!s8$?Q!s%+!#OK$!s<$@Q9@Q1Sf=!#?k0!s+k!#M{y!s+$`S9Af0!#8v+!$Nd$p+01^!$51%!s3$_!#9&+^O2S9B!vT&cp+01Q!#N0%!#:8/!$VZ$9C!s5,!sn$!t$&TQ1M!#N'F!ta$f9p+01Np+0!t[%Tp+01Up+01Z!#N,'4HDC0!#N4RMS9!#G-$6i2a!#Kw%!#G,$a!#FU,!#He~!#He~12^i2b!uM&!sa%b!s+$!uS%!#NF&NQ7Z!s/$LQ7M!#NF~!#NF~!#NF&Q!#N?68_!#UJ0K!#N:~!#N:~!#N:>!x$~!x$~!x$9!%hnr!&O^N3I!#mw+9E!#>6,9E!%iKI9F!&No3!&\>$Q1Sf!#6$$!#8%3KS9G!#7,&!#]F-!zw~!zw~!zwPO4S9HQ4NQ7QQ7Y!s/$OQ7P!#48~!#48~!#48@^p!#bR&Q!#[G~!#[G~!#[G?9!#46~!#46~!#46:!#E;G!&6C76<O2S9JQ3v!#Q=5K!&QcK:!#~X+:!#}Y,9L!$%919M!sQ+!sm74Q8>O4!si/!t$,z!t$1N!&6w0!tb>87!s`1O!t02!uB<|!sM/O4S9PO4S9Q!#SZf!&N4[!#~N<<O6S9R!#P]a!#~K$!&8Hb!tp:=O6S9SQ!&OB]4:Q8FO7S9T!#RG~!#RGy4C!#Qa8U!#Qa}!#QU/!#QDK!&IF&:!#>B&Q1Qf8!&J6+nf<O2S9VQ1Qf;f9O2S9WQ1Pf?Q1Sf4!#x?&PQ8UfAO2S9XQ8U!s%&!t#%;O2S9YQ9YQ1Sf;!'-M0!#Q:~!#Q:@!#x'09Zf0Q8\!#Q'+\O2S9[Q8_Q!#wE-Q8]p!#xN$!#P6H\!#w=$Jp!#wB6!#P$QHS9\!y?$!#BI~!#BI~!#BI9Q4NQ7TQ7X!s/$RQ7S!#BF~!#BF~!#BF@!#}m+R!#OS~!#OS~!#OS~!#OS~!#OS~!#OS0^!#8q+]!#NZJ]!t=&3a!#NL$1l!#NL8^!#^S-[O2S9_!yi~!yi~!yiK!~z&WQ23!s/$UQ7V!~z~!~z~!~zB1SQ3Gp!$2G,!s5,p+01L!#36~!#36~!#36~!#36~!#36RQ9FQ!#X{,!x'+!x7~!x7~!x7RO4!$hC%S9`!$hJ/!$>7%g02<bS9aQ64fv!$hL8y!$hL+jO1!$ha0!$qD'!$a[%!$q#C9bQ6RO2S9!%7E%9cQ2B!#E{&!$b`'9aQ9bQ6TO2S9!%3I%9dQ7I!sO;VO2S9!$0`%9e!#^|'!sO5WO2S9f!sO&f!&j/%!sO7XO2S9g!sO&g!$}}%!sO7YO2S9h!sO&h!tI'2!%X?/S9ieQ9ieg02=fS9jQ9b!$i\&3Q1!sG$kQ7?!s4%Q6RQ2B!$h|$!s=0TQ7I!s=6VQ3IO4S9l!s@4WQ2\!sW6XQ1lO4S9m!s@4Y!sq&nQ2sQ9kO1S9o!x9/S9pO2S9qeQ9qQ1[Q23eQ23eS9rg02>oS9sQ64fw!y]9z!y],k!y]+y!ye1Q3G!sC$!y]EtQ9oO2S9ueS9vQ9uQ4Ng02@8S9wQ1Of}Q64fx!tW9{!tW,l!tW+z!t_1Q3G!sC$!tWExQ7?g02A@S9yQ3<g02BFQ!$~{%X!&+Y$3S9zQ5QO4S9{O4S9|Q23Q!$}44{!yA%}!s>$!&@b$Q!sG$!sJ-|!zE%!t#&2!&r0'012WS9~Q!&\m'9}O2S:!#5J$^Q9}!sZ2S:!'5%:{O3S:!t3$UQ12flQ:2O3S:3eS:4Q:3!#8aA8iQ8lQ8nQ!$9C18pQ8rQ8sQ!$7j18uQ!$6X18{Q8|Q8}Q!$4lR!$4:4!$3g-!$2y-!$2lR!'3{&5cQ4H!#`D,uQ4F!#`9%!#`;/:5!#`;K;Q3{!#_~1:6f!sXA8:O4S:7f;!#^w,;!sR03x!sC3!t+,8!#`;C!sr'8>!s`19O4f4!tB=z!t_>87!$aQ/;!#`Z/:!uF$;!#`Zf!#`8<9S!#^$D!$5RD!#^'D!tP;LQ8J!#_R[!$]0F!&En':<Q8M!$3EE5!#b|_!$^N-50!#uX+:=!#aEd!tGL4!',t,:!'-smB!s}-?!#bWM!u/G8!$]:@:@!$5D~!#R3$!s+$!#bg&B!$56UQQ1Rf9O2Q9Y!#bs%9VQ9W!#bF%?O2Q9X!#A_'f6O2S:AfCO2Q:A!$4}+!$4s%!#:L$>!$4to!$4nf!$4h6:B!$Sd'_Q1!&1n$p!$Sq$lO2S:C!$4x+!$4k&]O2O2S:D!$4k+!&vz&S:E!$4n/PO1O2S:F!s5,!sq$!t-&!#cXH_!$[r'Mp!$[h&!$4p+Y!$4dYKS:!#K>$!#RA~!#RA~!#RA8!#@^~!#@^~!#@^c1!#yw,8!#ya3:H!#@LK<!#@L5I!#@L?<Q86O4S:J!${X=87f!$|q9S:K!#@L597!#?}/!$z~1z!ss28?O4S:LO4S:M!$Mi~!$Mi~!$MiM!$MNC7Q3TQ!$M>p33Q!$M0S!#>vf!#>AD!#=dm!u`%8!'Qa,!&Uf$!'6n$B!#=|AN!$LB~!$LB:!#>&W!$L:;6!$L:/6Q9=!$re&!#=y5^Q9>!#Q91!#>-~!#>-U!$Kv<:O!#lI-_O2Q:CQ:DQ:EQ!#=D:T!#=Go!$r;SLS:P!yc$!#cQ~!#cQ~!#cQ;!#Wq$RO2S:QQ6gQ9}O1S:RO6!#_~+1^Q6hQ9x!%TG$:S!%cb&!zE%:S!#Y43S:Teg02CLS:UQ9xQ9zO2S:VeQ3<p-0g02DQQ9yQ3<Q9{O3S:Wg02DnS:X!#\W$9xg02F2!sI0YO4Q!ss%:YO2!%cU,101S:ZeQ9|eQ1[O4g02L2S:[!sq'Q!#aM$!sr$O2S:\Q9{Q2sQ:\!#=2$]O4S:^eQ:^g02M;S:_p,2fxQ1Og02NGS:`Q6<Q3kQ3<Q5Q!s/,2sQ3<!#]^$S:a!t4$?Q7=O1g02OYQ6ZO!#^&$!s;%!t:%bQ7@Q9pQ:]!#g%+!#_&&|!#_&+mO1!#_?0!#`x'3G!sC$!%P`6:cQ66!#_'$Q5?!%m2%5?!+Ga&=Q5?!+Ga$:df~Q5Ag02P^S:eQ6SQ5sO1S:fQ3kQ7=Q6;!%_H$!s4,!%Yt%1S:g!s<-!s[$h!s7-tO1S:i!s7-uO1S:j!s7,3oO1S:k!s7-pO1S:l!s7-qO1S:m!s7-rO1S:n!s7-!tE$o!s7'a!s/'U!sI,6>!u4,Z!s=-@!s=,_!s=-B!ub/6C!s40D!s40E!s40F!s40G!s4'g034WQ4LQ79Q78!&bX$!s<$5_Q2Gg036gQ7:Q7!'V,$!sg,J!su0K!s40L!s40M!s40N!s40O!s40P!s40Q!yQ%!zN$3!s$KS:p!s?;qQ2sg02QgS:r!%`3$6YO1S:sQ!#i}2RQ43!#kF71XQ41O1!sB+!#k:7!&nP%2!zA%t!sS,!#k6&9n!s\31rQ!sO-!s=,!%gc%!sB8s!s=9t!s=9u!s=83o!s=9p!s=9q!s=9!u393!to96<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=%!#sB0!s$cS:u!t7$yQ9zQ2sQ9y!#:D$vQ2s!#;y%9yO2O1S:w!sF'Q!#<<$!s%%7=Q12O2S:xQ13O2S:yQ7=O2S:zQ7?Q!s4$!s/$xQ13Q7?!sV%!#r$$O4!%lB,6Z!%a%$:z!tO%{O9S:|Q6xQ1wQ11g02RmS:}Q10!%i1$2S:~!t#$!s9+Q!sU$O4S;0!#pv$:~g02T6S;1Q1OQ!#=Z%=Q:aQ:bg02U7S;2Q5?!#<~$g02VCS;!w1$:cO2Q:]O5S;!tb$!t?$8Q;0O3dQ3>g02VcS;5Q14f0O1Q14!+:$'UQ14f2O1f1f0!%nb&g02WAS;6f3f2O2Q!s/$1O2O3S;7!#H:$!%mG%;6!&se$!s/%0O2!sh&4f3O1!sA$!%{e%S;8Q;7!sB&4O1!t$$!sB&g02Wkf2!tO%f0n20!#A]&12!s-%0i2c2b!#u4$ci2d2b!%AG$di2e1n!s1$eS;9Q!uW4;8pB112c!s+$d!s+$eS;:f0Q1=Q5@Q1]Q5?O1S;;!#u[%5?!#uG&Q;6!sK%O!s1';;O2O3dO4i2f1!#F,$fS;<f4f3!u4&L!&|w02XOS;=Q64fz!#yw8}!s7'cfn!zc&!#B0'!#z<'3G!sC$!#ywC;>g02YTS;?Q:|O1S;@!x?%PQ!&z-&Q5Mf0g02ZXS;Ag02[`Q7@g02\hO2S;BQ;@O2O2Q5QO3S;C!%kH%!&$z$|f1O2S;DO3S;E!#N,,U!u_%]kS;FQ1Op+01@Q;>Q:|O4!&+D1zQ:d!sF%5AO5S;G!&+G,!%lR$!u8$^oS;H!u8&I!+ml$2`1S;JQ;>!se$g02a8S;K!sJ&LO3!&+D%!$&A$!x|$V!&@S1!wL%{!wL9~!wL,o!wL+}!wT1Q3G!sC$!wLEMQ!w?0!vf2}!|V'N!vc2Q!v^+AQ;M!v^7{Q5@!sF%!v^%O!v^5MQ!vQ%Q;JQ;M!ss&!v?9!&15=|!t7&B!t7&P!&?$-t!s@,!&0V=~!%5e+p!%0i$S;QO!&0V57!&IL2!&0H&p!&0H>~!&0HA;Q!#W5$;!'ZV&7`O2S;!#Oe%!sL'7!&IN%7`!&0K6;SO!&>r/!y^-}!y^8!w5%!ya+q!ya'!{Z%!z%13G!sF$!ydET!yd?!t$$!}O%UO3S;V!yj<CQ;T!yj7}!xY&C!xY&W!yj5T!yj/T!ss&!yj3!v:,~!v:<B!v:,r!v:/A!vE4Q3G!sI$!v=EXQ;@f1!v=51V!#:P$S;Y!vF&A!s5%ZO3S;[!vF<DQ;X!vF7~!vF&D!vF&\!s@+1!vF'X!vF/X!ss&!vF1!}&=!u~%!t2%F!t2&]!},4F!},B!wc%!}0+!%D+$;^O2S;_!}378j!}3:t!}3>!t3$!vk%`!}9?!&Xp%;_Q8k!}-18j!sA%8j!}-8a!}-0!yl$!v=%!yo;D!yo,t!yo/C!z:5!uR%!yoFbQ;@f3!yo86!us%c!v&&D!#7x&d!yl<G!u9&B!u9<E!u9,u!u9/D!uD4Q3G!sI$!u9Ee!{/6!tT%!y~%G!y~&f!y~+4!{2'e!{2/e!sS%!{23!v757!v7%g!v7&E!v7'h!v7<H!v7&C!v7<F!v7,v!v7/E!xm53G!sI$!v7Ei!v7:C!v7&H!v7&j!v7+5!v7'i!v7/i!sS%!v70!~AAE!t0&!'@C$S;k!~A4J!~AFGQ7mO2S;l!~27!%FV$FQ!%|E';m!~C:x!~CBG!x=%n!~C?lO2S;o!~F$l!#4#%;m!#8a+!sL&m!~i&m!~N8p!~N0!yj29!tS%qQ;nO3S;r!ya<K!ya&F!ya<I!ya,y!ya/H!s1,G!ya,y!yaHs!ya:F!xW&K!xW&t!xW+8!ya's!ya/s!sS%!ya1!uU/L!uU&G!uU<J!uU,z!uU/I!u`4Q3G!sI$!uUEu!uU:G!uU&L!uU&v!uU+9!uU'u!uU/u!sS%!uU-!|6AI!t-&!'<n$S;w!|64!'=0@8x!|%=JQ!%TR';x!|%:|!|%B!'<x<8yQ1SQ8x!{s'x!{s4x!{s&x!{s8y!#;C0!xm'N!xm&I!xm<L!xm,|!xm/K!y85!uW%!xmFz!xm:J!we&O!we&!&TQ+<!xm&!t|%J!t|<M!t|,}!t|/L!u/4Q3G!sI$!t|E|!z0/|!tn%!z0/!u=4K!u=&P!u=&}!u=+=Q1]!#mt$;~!sH,O3S<0f0i2g1x!wk$g!sz&!s`3!uw+K!uw<N!uw,~!uw/!x@63G!sI$!uwD<1Q:f!uw'<1!u-%2sQ:rO1O3S<2!v#<L!v#&Q!v#%<3!uE+>Q!uw%!s@%!{X'ef0O1Q<0Q;9Q!#YC'tQ;~!#Y;&s!#Y;2t!#Y;+~!#Y;%!#Y6$!#88&!#rU$s!#rU,sO2dO3Q;~O!$RA$>!t-$>!u45N!u4&S!u4&4!u4+@f0!s?,O3i2h1b!x#$hS<5f1Q5tf0O6!sx5M!sx&!'@Z$S<6!sx+?!#4,%!'@t&g02b;S<7!#4z=O!ss&T!ss&8!#4z3T!#4z?!#>2$Q!$=x/!+,Z%S<9!#5><P!sR/S<:!#5A8!sH'!#5D>Q!#StA<9!#5%$<9!ts&<:!#5L2<:!sI&:!#5L6<;!#5L&f@Q4N!vb&!x7/!vH&S!vH/!'ezN@O:S<<!uu,1Vf@!&N&$<=!w',P!w'0B!vW%>O2S<?O1S<@!v_/!sh%FO2S<A!w;,O!sb1BO1S<C!s]5JO2S<D!wH,BO1O1S<E!wK51VfBf!sr$F!wT&P!wTC?!w1&?!wT'B!wT4!%Rb%<B!wT4S<GO2S<Hf0Q4NQ<<Q<Gg02bUS<I!w5Mp+01Nf@Q5PQ3>fzf8O?S<Jg02cnS<K!u}+1gQ5LeS<LO2S<M!#67/N!#67;Q!#67'!vW&!sA,P!s1,O!#6:'!sL'!#6=Bg02dLS<NQ:qQ<L!v'$1!xF$KQ4Lp!|^-B!sk$1S<Of<Q<LO1S<PQ1wQ1>Q<OO2O6S<Q!x'&<MQ<OO3S<RQ!um+AQ1j!um%SO2S<T!um0O!um<R!um0C!um/Q!ux4!~6,!umDQ!uh&S!uh+g037oS<UQ2G!~#%1S<Vf=Q<SO1S<W!ua'V!ua%X!ua'TQ<VO3S<Y!ua,B!&Y'%5I!,L7+5I!#7}$!ux$ZO2S<[!ux0P!ux<S!ux0D!ux/R!y55!ux%D!uxNZ!xb,!sc+O1S<\f>Q<ZO1S<]!ur'\!ur%^!ur'[Q<\O3S<_Q!&[z-C!#3g%`!#3g+S!#3g/!'J6&<aO1S<bO3S<c!#30/C!#3g%d!#3g+!&Hr/S<e!#=q$f!s]3JO2S<g!uB,E!uB%hO3S<i!#3j5E!#3j$j!#3j%!'Jn5S<k!#3m0!'-p%<a!#3m&!&}#%S<l!sL-!$pY%<!&}&&S<mO2S<nO2S<oO2S<pO2S<q!#=x%!|~/S!u`-3S<rO1!sH$UQ1>!#b{$!vq%TQ7x!zc%sO!$A$$h!$j0%<a!yE$!uY%]!#@A$!sJ'!{,+bO2Q<rp+01@O6Q<`f!xH$tQ4NQ<fQ<p!tg,!{x&eO2S<uO1S<v!t^3R!u,/!&MC$<wO1!te'S<xg02ePS<y!tg$!s|$1]Q<u!v=$w!s;%!w:%Q1]O2S<z!uA'e!uA'2f0Q<w!u<'S<{!$kC8!v8$O3S<|!#Bh&!vi$Q<|O3S<}eS<~Q<}!$QiA!&#W%|O2S=0Q1}Q94!tl%S=1!%~z5[!up&!&3t$=2!%yn3=3!%yn5=!yK$!z$-0S=4!%~}8\O2S=5!%~}/]O2S=6Q!%x#$9!&8/1S=7!%~s2_!tc58!%~s8_!te59!%~s5a!~00S!~0&=:!tq,!|6$!ug-!sP%T!vC%;O!&#,0c!sK0!':3$=<O!%~%2==!&#&7p+01V!sZ%>!&#,-p+01WO!%|u8X!u%%!t,1?!&#05Y!&#05=@!&#0;Y!s~2!sU$A!&#,\_!u6:`!t6/S=B!&#,;o!se1p+020!s`/C!&#&721!t6&!''~%Q!&#&32!#:1&e!sH%!sx,D!%+j/12Q1!+3g?!$P4>g0397Q1!%`~$7O3S=EQ39Q=EO!$Rs&!$OiDS=F!tS&!~o$Q4R!+:F$S=GQ=GO3!wk$!$Lm%S=Hf0!uN&hO1p+025O!sz%!%[<~!%[<~!%[<8=IQ<ug039ZS=JQ<eQ!#5oF=0Q=1Q=3Q!#4X1=5Q=7Q=8Q!#311=:Q!}h2=>Q=?Q=@Q!{yS!{G5!zw/!z11!$THD!%[D19JQ!+j=5S=!%[9L9!$^k&x!+iJ-S=!%[92=M!$`k?9Q87O4S=Nf9!s[/O!s5/!$`L,3y!tG+!$`:'!sP-!sC,vQ12f6O2!sn1S=PO4S=QO4S=R!&[YY:!%V7+8DO8S=S!$_MY:<!%Xx:;O6O7S=T!$_>`7Q!,&b/=U!tvZ!$tPF!,'@&Q9RO7S=V!$^qCI!$`k~!$`ky!v>X5Q12Q54Q40O1S=WO2Q3`!#7t,!sc@=E!%rQ+1X!si&X!,B?+!$aa5S=Y!$a]w!$aK&!#3oC4!$te$Rf9!#;e+ZQ1PQ4of:O2S=[Q1Q!$>l$S=\Q1PQ1nf=O2S=]!#Jk'f4O2Q1Sf4!#Ji&=^!%\1+!%\#%!sQ$=WQ4Rf:f;O2S=!$#m%=_Q=X!#@w2!s+V!$aWZ!$aE%S=`!$xG&26!#?o+5!#?A'!#<`&!&,l4hO1O2!s^&!+p8G!#=R-!$aP$ep+01jp+01kp+01l!$aDRES=!&TY%!#<2,!$aD~!$aD~!$aD+2O6O8Q<df1O6Q4NQ<iQ<o!#O_%<h!#OL1!#SV$F!#da$!{e$h!#PZ&hO2Q<gf0O6S=b!so$kQ<n!#Sq$f=f1g02emS=cf1Q5P!#^[%0O5O2i2i2Hr!ss$ii2j2r!#H-$jS=d!sm$lQ<mf~!#@%~!#@%~!#@%X!#?[,!#='D!#<\D!#;}D!#;PD!#:_~!#:_~!#:_vS!#:OT\!#:??e!#:?~!#:?D=ZQ=[Q=\Q=]Q!#9N:1RQ!#9E,!#9{$!#9E~!#9EFfQ!#79~!#79~!#79?!%Uv%O4i2k3A1!%X]$ki2l3A2!s3%li2m3A!y9&m!sS'n3Hms!s9$n!s+$fi2o4__rc!s4$o!x|$ni2p4Hinv!s4$pf1f0O2n211100001012!s/$0!#7'$fi2q3Hf!#7D$q!sSEr2H!+K@$r!sRC!s+$V!sL'0!sL-12g000i2s1!,nd$si2t4Hsok!s4$ti2u3Hf!&@_$ui2v3Hv!s3%vi2w5Hpin!uy%wi2x4Hsc!,fL$xi2y3Hs!v$%y!$0N6!'XxG!s7&!'XyL!'VC-ei2z3H6!~&%z!,ol%H>S=gQ60O1!'J:,!'Q/%!'HQ,\Q3=Q6]Q!'PB/=hQ!'Hg+=iO3S=jQ!'Kw1=iQ!'K=-!sY,f0Q=gQ6oO1!'K+/=hO4eQ!'Jt&Q!'Jo6=jO3O4S=keQ=kQ!'Jj%!'J]&=hQ6wO3S=l!'J<2=lO4S=meQ=mQ!'Bp'7EQ!'?Q5!'>yF!%c|~!%c|b4h!&3QS!s%%!'569!'4U33y!%6M28O4S=nO4S=o!%Pd7:J!&]o%f<Q!'2m%8@O4!'1|[!'1?WAQ50O1!%IL+=pO8S=q!sp+!&~Xn!s+$!%1FGQ8[Q8!#9>4!&vy~!&vyu!s+$!&vnD!&q`78dQ8fQ8gQ!&pI7!%B[~!%B[k8eQ!&h/X!&g@3!|O:!}/&x!%Ar%!&gM&=r!&gM5!|dE!{[-!&_?~!&_?<!s+$`Q9AQ!&XY&!s+$!&XN~!&XN~!&XN1!s+$!&XC;!&K=7!&F@~!&F@~!&F@`!&Eg9!&E'33y!&Dq19NO4S=s!%cJ:!s+%!#iG%:Q8>O4S=tf:Q!&DZ59P!|@S!&=v~!&=v/Q9ZQ!&8_~!&8_~!&8_A!%y~,!%um%Q!%sX%!%r#&Q!%p0-9}Q!%o>$:0Q:1!%Tc~!%Tc~!%Tcd!%mk9!%mD-!{\&;Q:8O4S=u!|2::7f;Q!%l<5::!{uR!%c2~!%c2<Q:BQ!%\~~!%\~~!%\~~!%\~~!%\~~!{D%!%\c8!%\<-!{D&<Q:KO4S=v!{D4=r!%[N1:L!{7S!%TE~!%TEAQ:OQ!%Nt~!%Nt~!%NtA:QQ:RO6Q:TeQ:VeQ!%Lo-Q!%L<$Q!%L7+Q!%L273=Q!%L2'S=wO3S=xQ!%Ki0!%Jr1!%JX%Q!%JS%qO1S=yQ:q!$YS&Q:sQ:uQ:vQ!%9#,:{O9S=zQ=lQ1wQ!%7_3!s@$O4S={!$=7$:~Q!%7Z1!td%!%74/={!%74$Q!%3;<Q;=Q;>Q;?Q=zO1S=|!%1z7Q;AQ;BQ=!&+3$5QO3S=}Q!%1O3Q!%1J0=z!$aC'!%137Q;H!tD&~!$_n'!%1%$Q;K!s@%>0!%0|I;MQ!u20=}Q!%/YB!tm/O!tm5MQ!te-!%/B%!t]:!#_C5!%/'0rp!%/'-!%+X:;T!u:5!%'%A!u:/!%&j7!u:-!%&j%!u:4!tL'XQ=|!%%R,=}Q!%%/B!tL/!%$p7!tL-!%$p%!tL2!vX7]!vX4!%$V'!$~&4;bQ=|!$|g,=}Q!$|G?;e!u+0!$zj7!u+-!$zj%!u+3!t:,!$zJ>;i!t:0!$xm7!t:-!$xm%!t:0!v>7k!v>4!$xS'!$ur4=}Q!$u[?;s!tr0!$s~7!tr-!$s~%!tr1!$s~0;u!sx0!$rI7!sx-!$rI%!sx-!uj7w!uj4!$r/'!$oi<;z!tX0!$n44;|!tX/!$lq%!tX/!s`&!$lW2qO1S>!$jO%!sP%S>2f!#lU$!$lR=<1Q=y!t=$!$jz2!$j`/!t$%!$j`6>2!$j`/rQ>!&;R&5qO!$j`1r!$j`'>1!$j`=q!$j`,q!$Ya$>1!$j`'>1Q!$io$r!$io,!$iU0!wS$!,'K'!$iP4!$i60!sT$!$i6'!$fFF!sX$!$fF'!$bG/Q<JQ<QQ<RQ<XQ<YQ<^Q!$YI$<cQ<qQ!$TD4<vQ<xQ!$SU7!$SA-<{Q=IQ<uQ!$Ch~!$Ch~!$Ch]!$CB9!$B^$!#F`'!sC2O!#F}/9Q=PO4O4S>3!$ASd=pO8S>!&u?+!$:7~2\Q=`Q!$4a~!$4a~!$4aU!$3|-!$3A~!$3A~!$3Ap!zqE!zJ/!$-B~\Q!$'r~!$'r~!$'rK!s6$!$$r$l!s+$m!s>-!$'V%!s+$!$'N%!s+$p!$&EGq!sLH!$'9c!tl$!$&[$!-xI$u!s+$v!s+$w!s+$x!s+$!$&^]5Q!$&^]!s/$zf0O1n10212h12U01021112s1112!$,G$!-yG$ji2{3H1!-I:${f0O1Q=gQ5y!$'/+3Q1OftQ64fo!%X%8r!$q''fcO!%X%&q!s-&p!$pz'!sC$!%,wC>5O3S>6!$+K,!$+B'!+V5->7!$+B,>8!&WF5rO2O2S>9!tK$!+T59v!+UTIe!u$$!w$%J!s-&WfbQ1^Q>9!+c0$6gQ>9!+UJ?uQ!+O/$!+Lj$p!vj9s!vj,d!vj+r!vr1Q!+i}%!vjE:Q6UO!+jI$O!+U?C>:!+U?;tQ>5!+U?$!y'&>6Q!wH,!$01$1!+TK&>5!+UD'>5!+UD+O3!$0Q+!sv$>7!sv$p!sv%O2!$0W,!sF$!$0W'>8O3O4S>;eQ>;Q!+TC-uQ>:!%y;$62Q>7Q6vO3S><!$0a,uQ>:Q><O4S>=eQ>=Q!$v{-qQ6zO2S>!#DD$!yR-tO2O2O1!%&r1q!+Sf$>?!sU$c!y+$!z=$@!sM3CO2S>AQ1]fs!sH%B!sH3FO2S>CQ1]f!%67$>D!+K'$>EO2S>FO2fmQ4NQ>@Q>Ffl!s1$BQ>Efk!s1$DQ23fj!+Sf7!uC%!yz%q!yz9t!yz,e!yz+s!z&1!{\&!yzFG!+Sc5!vA%6hQ>GQ!+S[4!v8$!sD'!+SS3!v4$!sD'!+SK5>HeQ>HeQ7<Q>GfqQ7@O3S>IeQ>IQ!$6$$!$yx,fuO2S>JQ1SfuQ7IO2S>KO2S>L!sK/Q1cffO1O2S>M!$Sf$ffO!&Ld%>!x`$O!sz0tO2S>PQ1Sft!&b|$>QO2S>R!sK0sO2S>SQ1Sfs!&N,$>TO2S>!%0U0!+jB$O2S>VQ!+Q1$!tG,WO2S>X!y+&YO2S>ZO2S>[O2S>\O2Q4!+Q-GuO3S>!+Q-+fQ>]O3S>^eS>_Q>!+Q-KyQ!&hM$O2S>`O2S>!+Q-0zQ!&0h$O!$oc4f{Q!%n7$O2S>b!$G42S>c!$xs1f|Q!%jA$O2S>d!$sS3>e!$sS5>dO!$sL2>f!$xm4f}O2S>g!-Ct+~!$rL31@!tp5h!$xn2A!td5i!$xn8A!tf5j!$xn5CQ;^O2S>kQ7i!$u|1!'{n$O!$xO0!&T8+fv!vG%!$K,3S>m!$xL7fw!sW%n!'xP/x!$v6,7o!sp3o!$x71fz!$x45>p!uy07p!uo3q!$w}\A!tm-<!&Yr'S>r!$wn;Q!xH5R!vA,S>s!$wn2<wO!$w]51T!tP&G!vT%t!sj/u!$@Ns!s+53{!$6F+!#Ss+!-v|-<Q=nO4S>vf1Q!+K4]!+JOY!$@60>wO8S>x!$@6~!$@6H!$dm&1!,_A$S>y!s6&X!x~,WO2S>zO2S>{!$e'+J!#6}'|!$e-/!+V%$>}!s5,!st$!sn$p!'~C$!+:{PGp+01Lp!&Gp&!'l'%!+:{Y!vp$!$Br~!$Br~!$Br=>LQ>\!s/$JQ>KQ!#:P5!#WF3>aQ>cQ>eQ!#8O1>gQ>hQ>iQ!#7#1>kQ!#6$1>nQ>oQ>pQ!#4`R!#4=4!#3m->u!'6l9!yU'!+:[$Y!xw$O!'6b~!'6b~!'6b>!x,5!$Gv@!#:Q$>bO2S>~!#:M+>d!#7P';R!#:I1?!/\D/Q7b!#:E3?1!#>~57b!#=>3?2!%8m8@O2S?3!%8m/A!#9b4B!#<}3?4!#?+2C!tj55!#?+8C!tl56!#?+5EQ>lO2S?7Q8q!#?+2w!#?+%;o!td18!#>c8!+i8$?9!#>c/z!#<t,8v!uV3:!#>c2|!#>c5?;!uX08w!uN3<!#>c\CO!%7b8DO!%7b-?=!#>r;S!x65T!s`/>!%7b71U!t6&HO!%7b91V!sH&!,cw%!sx,?!$NVv>vf1Q!+6>F!#=?,!$Mr~!$MrEf0Q9[!#5a%Z!+&5-[!wQ,ZO2S?!/k&&!vm$MO!${G5!-a8%!s2'p!'KZ&Z!+&2P\!+&2$Jp+0!#yO$!'Xz+V!+&2a!vt$!$PT~!$PT~!$PTO>OQ>[!s/$MQ>N!#=U~!#=U~!#=U?>|!#D@0G!#=P~!#=P~!#=PQ!x$~!x$~!'M44!#IT,!x7~!x7~!x7P!}M&RQ>Z!s/$PQ>Q!}M~!}M~!}MC{p!#N]&M!}H~!}H~!}H~!}H~!}HW!$_ia!$,j/tf:Q!'~82f:Q!$_f%!'|/F!#AK-!$^}~!$^}2f0Q>y!#Eb+XO2Q>|Q!#Vo-Q>zp!#Wx$!#@QHX!#Vg$Fp!#Vl6!'rMR!ul$!#5b~!#5b~!#5b>UQ>Y!s/$SQ>T!#5b~!#5b~!#5b@yp!#]<&N!#@+~!#@+~!#@+~!#@+~!#@+T]Q9^f0Q92!w{~!w{~!w{K!}4&XQ!'p\$>VQ>W!#`n~!#`n~!#`nA!%IC%!#h$&!s5,p+01H!#JN~!#JN~!#JN~!#JN~!#JNa!x'+!x7~!x7~!x7R!'p\'O!'pY5Q!'pT$r!$,:8u!$,:+f!$,:'t!$,B0!$$~&!$,:C?A!'pT$?!&2q%?B!'pT9?A!'pT$?C!sO&C!'pT9?A!'pT$?D!sO&D!'pT9?A!'pT$?!-gU%?E!'pT9?A!'pT$?!0F7%?F!'pT9?A!'pT$?!0H1%?G!'pT9?HeQ?HeQ9jQ?AQ9pO2S?IeQ?IQ9rQ9sQ69!'m'$?JeQ?JQ4NQ!'l{$yQ6iQ9{O4S?KQ!'kA7w!t-%L!s>$!'kA,6|!'k29Q!'k/'?LO!'9R&?L!sT2!$,Y9wO3S?MO!$,Y&hQ?MO3S?NeS?OQ?N!#3-B~Q?0Q?1Q!#kX1?3Q?4Q?5Q!#j&1?7Q!#iL1?9Q?:Q?;Q!#h+R!#gR4!#g&-!#f<-!${di!s+/:7!'jL5f2Q!${n%!'ggF!#L:,!${B~!${B?f!,8u,!'\0+!-Tm$S?P!#fs+!#ff&Y!zZ%Q!#ff+L!#}&&?!#lG0L!#nc$!sM-!sq$!t-&!#M;H[!#}#'Ip!#|u&!#fn+U!'\0Z!vw$!#=j~!#=j~!#=j8!}b~!}b~!}bf!$~,<!}e0J!'[e5f2Q!$~7%!'YsF!}e/!$}p~!$}pDf0Q9_Q?PQ?QQ?RQ!|q;T!|tp!'O]T!v-$!#BO~!#BO~!#BO;!#<G$!$Oy%?LO1!'OT-6k!#<m'6j!#=C3eQ:UQ6iQ9zO2!'O6%Q:WQ!'Ny$yQ6iQ!'Ni&!s1%!'Ni1eQ?K!%$u&[!sY,]O4S?TeQ?T!%%,4=w!%$d/uQ76!%$d2z!%$d,nO1S?!'J',!'L9,!'L+'!'K|'!'Kt'!'Kl'!'Kd'!'K\'!'KT'!'KL'!'KD'78Q!'GD;?V!%&5D?WQ><!%&57!s@$O4S?XO!%&5:!v5$!':d,Q!':_$76!':_%!%&N,?X!%&NG9bQ;?Q?WO1S?Y!%&N>?YO!%&N'?Z!$M'%!',h$x!&TD8;FQ1Of{Q9bQ?W!'#<3vQ:df{Q5!-H30!$My$9bQ;H!tc&[!$uj&9bf{Q;K!s=&\!%&jI9tQ!uN0!u12y!u1?|!sd$!u15wQ5@f|!u1:tQ!u%-tf|Q!ty:!'3J=xQ5@f}!t-35o!s:&!$QL%!'3A6z!$0i+l!$+D$S?!-aa2GQ1]Q>!'3A:l!'3A>z!&YuA?!-aT%?]!tV&>`O!%']'!sI%>!'3>%>!'3>6O!%,a764fy!#Ot%:c!#O$1^!xL@{!xL?~Q?^!xL7yQ5@f~!xL9?^!xL-?^f~!xL5!u'&;>Q?Y!%-@,!th+;YQ;D!tb:p!%3t&!te6z!&dy%@!th1!%-_'>!th-!%4$&!tk2!%29Cop!%29=!wP%|!&WJ;!'4-&!':U$!#TA%!'7Z%!'C3'!':;$!#TICQ?Y!%/n,!vZ,cQ;U!vZ>CQ;T!vZ/!%3M,!%/y'T!vF/!%3M%!vF3!tE3gQ;Z!tE>DQ;X!tE0!%3F+!%0+'X!tE/!%3F%!tE0!%3DC!wc$!%3D:!t}0qQ!'3d6!%3?0!t}/!%3?+!%07'e!t}/!%3?%!t}1!%2}3!sx/!%2}+!%07'i!sx/!%2}%!sx-!%2{C!uu$!%2{:!tX+J!&_1%E!ze<H!ze,xO!&_-,G!s1,F!zk,x!zkHW!%3{6!%1O's!up/!%3{%!up/!s`&!%3c+!%1O$nO1S?_p!'#P'O3S?`!%1O2!s[2!%4@$?U!t=+!%4@%!&u`'!tB1!sb&!v5%!#3e$M!#3e0>Q!tQ%!s=%O!%1x/?`!%1x/oQ?_!%1x&nO!%1x1o!%1x'?_!%1x=n!%1x,n!%1x$?_!%1x'?_Q!&uZ'!%5X,!&u@%O!tq+012hf1Q5o!%2G,!%6t,?!yc&!%6t'!%2G4!%5G,!z9'!%5t&Q1!&tW<MQ7vO2S?aO!&tH;LQ!--6'?b!#<r9~!&tBAM!#<uB!&b}%?!&Z?&?b!#<u2?!-6E%?b!#<u=!%4w-!w6/!v0&O!v0-!&sf-!&s\-LQ7sO2S?!-hN1!&s=-KQ!,Z_'?!-dQ1!&s,&!sE$!v06!&rv'L!v0C!+X6%?!&\R&?d!v04!$N~%?d!&rv4?eO2!%7R'?eQ!&rnRJf@Q5OQ3>fvf8O?!&m<%!&rU';|Q<NQ?V!&q28L!v>'3O1S?fQ!&q$'?fO2O6!v%'MQ?fO3!t%'!&pi&<1!t%'!&oK+!&fL%!y'$1S?gQ!&o?'?g!sx/TQ?g!sx,!&ni0L!#6^;!&t+&!#U1$@!#6a-N!s1,!'/&&!#oS$@O!&niH?V!&ni5@O1O1S?hQ!&nb'?h!u=/[Q?hO3Q!$v_'!&nR-OQ8~O2S?iO1S?j!z90!&n6,N!uC&!,`o$?kO1O3S?l!sS-!&n+,A!t]%mO3S?n!zo4!&m{&!/BF5S?o!zr1i!zO&i!zr'k!zM'p!sL-k!sL&k!&J8&?qO2S?rO2S?!}1$tO2!&mx5O!uJ-3S?u!&mx0<@!#6F&!#lU%?i!xB$!u;$!&mf&!sJ'!yT+jO2Q?uf{!&mc'Q4NQ?lQ?t!&m`2?kO2S?v!tC2C!tC+!%@e1?vQ?k!%@e+?k!t['2f0Q<B!tV0!&l}7PO3S?wO!&l},AQ?wO3S?xeS?yQ?x!#baA!$[;%tO2S?zQ1}Q??!$S4&{!$Zz0{!$V\4|!$Zz6{O!$Y43}!$Zz8XO2S?~!$Zz/!/?V%1RQ?@!$X@1@0!$Zp2[!t`4@!$\\08]!tX2@2!$Zf5]!#jD/O!#Pm%@3Q=6!sn&:FO!$ro0_Q9!$[k0!to$4!$Z{7p+0!-Y5%@5!&l-2SO!$Y:+=;!sv36!$[%1p!&mT$!ul57!ul0=<!ul38!$[+\[O!$[+8\O!$[+-@9!$[+;k!se1p+0!&BB-S@:!$[+8m!t6&!&lx%Q!$[+4n!sH&aO!$[+0@;!$#v/=FQ!&im,d!&SA$1O!&im~!&im~!&im=Q?vQ=JQ?kQ!~WG?zQ?{Q?|Q!}T2?~Q@0Q@1Q!|:2@3Q!{G2@5Q@6Q@7Q!yvS!yD5!xt/!x-1!%L{[!$E~/Nf9Q!&h}2!%MB1=QO4S@<!%L{d>wO8S@=!%L{~!%L{0!#y%&22!|q+2!|C,!{]'!$`I4dO!&\j%2!&\jM!|O'!#n]$ap+01fp+01gp+01h!&\jT@!|C%!%O/~!%O/~!%O/H?nQ?s!#OR&m!#>Y/E!#>Y'!#?R%m!&\^'!s`$oQ?rQ!&\['Q!&\V$O!&\V-!se$i!s+$j!sY$pQ?qfz!~c~!~c~!~cf!}zE!}S/!%P+~\Q=fQ!{G~!{G~!{GB!%P+~!%P+~!%P+s!/5o3!%Os+oQ!/2q<!/0;-!%Oe${!%OeJ!#pm=lQ5@fq!#]~0!/=5&`O1O1!sC&!#pv=n!#pv+!#BX%S@?!#[;8fm!sL+S@@!#[89`!#q+>n!#X'A@!'K{%@!'K{&@!1Gy$!#X',@!$tP%@@!#q+?ei2|3K3!+2>$|i2}2K!~1%}!y/+0!yU9i2~3K2!s3%~!y\7!sS0303K!#39$30!sSE13K!#3`$31!sSE23K26!sS$2!sSE33K27!sS$3!sSE43K19!sS$4!sSE53K!-P7$35!sSE62K!t#%6!sRE72K!s~%7!sR=i383HK'pB2138i392HB!s2$9i3:2ZS!s2$:i3;4Hh63!s4$;i3<4Hcbr!s4$<i3=3Hop!s3$=i3>4RD!s4&>i3?4!1Oh&3?i3@4Htab!s4$@i3A3Hcb!tm$Ai3B5Hhold!s5$Bi3C5Hbits!s5$Ci3D3H!#92$3Di3E3H2!uM%Ei3F3H!-T1$3Fi3G3H!-T/$3Gi3H5Hdidx!s5$Hi3I2HM!s2$Ii3J2HK!s2$Ji3K4reg!t7%Ki3L4!tE+Li3M4!tb+Mi3N4!sv+Ni3O2o!u3%Oi3P1m!s1$Pi3Q2SV!s2$Qo").
Qed.

(** DL2: +0x4d0 .. +0x4b4, the second-level distance code (L2's twin on the distance table) *)
Lemma blk_DL2a : forall SV m ob didx hold bits regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 13 = zw (code_op (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> code_op (code_at s (is_distcode s) didx) < 16 ->
  code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx) < DCN ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4d0)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
   /\ KC R
   /\ getr R 11 = zw (DC + 4 * (code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx)))
   /\ getr R 10 = zw (code_bits (code_at s (is_distcode s) (code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx))))
   /\ (forall r, reg_in r [6; 10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6a_3 ()) [] "#4=2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1pB1000g004ZQ12!s%%g005hQ!tH$6TS1A!t?$!t7&BO1S1CQ1>O2S1Dg0079S1Ep,2spp,2ZPp,1Sp,2I0p,2P0g008Lp,1sp,1cp,1rO3S1Fg009US1Gp,1s!uf$;0S1Hg00<=S1Ig00=QS1Jp,1Sg00>e!sM%O4S1KQ1HQ1IQ!sC+@@S1L!sF,Mf0O:S1Ng00A\g00C3S1Op,3mem!tp$g00DGS1P!uZ%EYp,1cO1O2S1Q!u3/P0f7f6f5O:g00N^S1Rg00O9S!tA$OUS1Tf5O2S1Ug00P3S1Vf5g00QJQ!tZ+1S1WO2O2g00J]S1XQ!wI$K7S1Yf3g00L8S1ZQ1Cg00GjS1[Q1AQ!vy%\O1S1]g00L[S1^g00M7S1_Q1CQ1]O2dO3S1`!s~$MZS1ag00[IS1bQ1Mg012_S1cQ1[Q!x}%df6O!yh$O3Q!tQ$Q1Yf4Q!tG$Q!tB&6!s+$!xJ&eO1S1fO1S1gQ1^Q!tE&g!tE$O2Q1ag02hDS1hg00VLS1ip,1s!uk+f7O3S1jO1!t?15!t?-6Q!uV%kO1S1l!t2-l!t2,f7!sf16!u#1!sf$mO1S1n!sf-n!sf5RQ1SQ1Tf8O2S1oQ1Vf8!sj$!{|$pO2O2!sJ,:O2S1qQ1Vf:g00POS1r!t~'!v9&sf9O2S1t!s^%VQ1hQ!uu3<O3O1!s]$!}9$u!sO&bg03:fS1v!sW4=O3S1w!{g$aeS1xf<Q1rQ1s!t'$wO1!x'$2Q1W!x^$RU!{/-p,2ra!|f/!}26p,2WBp,1Cf@g00SoQ!{q0!s_%!{Z0Af@f?f9O;O>g00UIQ1Of@Q1MQ1dg00HHS1yQ!s%'g00HgS1z!v<%{O1S1|O1S1}Q1W!u_3O2S1~O7!uv4?O3Q12Q1hf0O1!s0$bQ1vf1O1Q1xf@!v'%f0!u}'2g00c]S20!sQ,2!sQ%A!sQ&!vP&S21O2!yW$2f0Q21O3g02i\f!we$!xa&Q1hf3O1!x;'f!x%'!#6[$<O1S22O1S23O1S24!~%%3<?f4!sj0vf4!sj+!s2$!sj-!s%423!|%$1S25!s/%!s3%6O1S27!t0%2HWS28fD!uF&4O2S29g00_LS2:!s8$Q!uu/5!uu%DQ29O2S2;O2S2<!uq+3Q2<O3S2=eS2>Q2=!sa'hf6O!v?,5!s7'3S2?eS2@Q2?!sP'!wv2GO3S2A!s`+7Q2AO3S2BeS2CQ2BQ!tq%7O2S2D!v1$TQ1sO2S2EQ!}7$!s7$tO2!#9i$!s+%S2F!vk'!sQ$Gg00`4S2Hg00`PS2IQ1sf:f1O3pB0000i202HapB0120S2JQ2GQ2H!sh'!vS$:O2S2K!t4-!sP$L!tl%g00\aS2M!zW+2NQ2E!sf&!s=,!t{'!}D$!sT/O!s~'S2P!s/'Q!tS&!tz$!sT+!u%,!t{'R!t{0!sq,!tq'Sg00a4S2Tp,1S!y_$9O1S2UO2S2V!s\%p,1SO2!sh'!s@$W!us'x!s]$2UO2!w$3X!ur%!#6@&!s%/!#54$2YO1S2ZO1S2[O1S2\O1S2]O2S2^!v<-]!v63!sH$_!v0,`!s/'a!v01]!v&5b!v&1_!v&3c!u%-;O1S2dO2S2e!t\-d!t\3!sH$f!t\,g!s/'h!t\1d!t\5i!t\1f!t\3j!{A&OO2S2k!tS+fP!tR1fQO2S2l!wE3m!tN/fR!tM5n!{+6RO2S2o!tW3p!v5'G!zQ,q!v3,!s=,!v90!sT/r!v?,s!s/'t!v?0!sT'!tv5u!vE1r!tl3v!|r+bES2w!tC,x!w~-w!|r9!sT-y!tq,z!s/'{!x21w!tq;|!tq1y!tq3}!v_'pO2S2~!vY-p!vS3pO2S30!tZ+3!#GP%S32!vM1p!tT433!tT030O2S34!tW035!{G,!}&$36O2S37!t_,36!t_2!sH%8!t_,9!s/':!t_036!t_5;!t_18!v523<Q2TfZ!z9&JO2O2S3=!{K&ZO2S3>!z[0KO2S3?!#47'1xf\!s@&LO2S3@!#4133AQ2Tp,2ZP!#4d$3B!sa%!s9$O2Q!#4t/!sL'!sj3Cf3Q20g00d7S3Dg00d]S3E!s\$sO2O2Q2EeS3FO1S3GQ39f6Q!s3%HQ31f9!s3&IQ2zf<!s3&JQ2sf?!s3&K!uf&_O2S3L!~60`!t[,S3MfB!sX&NQ2gfE!s3&OQ2`fI!s3&PQ2PfL!s3&Q!t#&T!#341!v#$R!t#,Sg00e>S3Tg00e^S3UO1Q10Q3UO1g013ZS3VQ1!#P-$fhS3W!s3'j4S3Xg00gjS3Y!s;'hUS3Zg00i4S3[Q3[g00iTS3\g00jXS3]!#B,$kCS3^Q12Q1TO2S3_g0148S3`Q!s<&sO2S3aO4g00m0S3bO7g00n2Q!t6&Q3\O2S3cg00nTf0f2!wf%oFS3dg00ofS3eO2S3fQ1XQ3dg010Ff0f2O2Q3eO!s7$!#Q%%Tf1O3O4S3gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2Ef0i247__arith!s<$4S3hi257__sat85!s:$5i26!s7&3!s7$6i27!s7&0!s7$7i28!s7%78!s7$8i29!s7&6!s7$9i2:!s7&4!s7$:i2;!s7&2!s7$;i2<!s7&!s{%<i2=!s7%6!s{%=i2>!s7&!tg%>i2?!s7&!t4%?i2@!s7&7!s7$@!s_'A!s=&9!s7$A!t/'B!t@&1!s7$B!tW'C!s=&!ue%C!u#'D!s=&!tL%D!uO'E!s=&!tA%E!s+$8i2F!s=&!tA%F!s+$7i2G!vX&!tA%Gi2H!s7&!u}%H!s+$6i2I!s=&!vM%I!s+$5i2J8heq_here!s8$Ji2K6heq_o!xS%Ki2L9heq_didx'!s9$LQ!#FB%!#Ev$!#EF$DQ2FQ2JQ2LQ2NQ2QQ2RQ2SQ2VQ2XQ2^Q2aQ2bQ2cQ2eQ2hQ2iQ2jQ2kQ2mQ2nQ2pQ2qQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q2~Q32Q33Q35Q37Q3:Q3;Q3<Q3=Q3AQ3BQ3CQ3GQ39Q3HQ31Q3IQ2zQ3JQ2sQ3KQ3MQ!~{$Q!~t$Q!~m$Q3QQ3Sp-0!s%%!#Yb'!s%8g015CS3iQ3Ug0178S3jg017dS3k!sD%8MS3l!s1%96S3m!s1&WS3n!#C[$2S3og016OS3p!sz$y!s%1}O1S3qO1S3rO1S3sO1S3tO1S3uO2S3vO3S3wQ!t<$Q!sg%3tO2S3x!s4&1zO2S3yO3O3g01:5S3!s7${Q!u&$Q3{Q3TQ3UO1O3O3S3|!#4w-<S3}!sx$!s+;!#5=$f:g00fJS3~Q12f:O2S40O4f:!sL'!s=$8O2S41f:!s['O4S42O4f3!s7,!sX,!s^-4O2S43!s^1!t&35O2S45!sJ/O4O4f1!t{9!s6;!sq$9O2S46!sq4!sk<!sa-7O2S47f6!tx/8!sp3S49O4Q!#8a+gFS4:!#7L+ZQ3[!s%$\Q!s=:3X!s=9]!tW$_g00kfS4;Q3aO4Q3bO7S4<g00mPS4=Q3[O1!t#:g03=M!s?7O5S4>Q!sc'!tMBQ4;g00lMS4?Q12!#S[,eO1S4@O1S4A!{Z$4B!tm&O8O8Q!tiA!v%ZQ4;Q!tU&!wa$C!v/+D!uEL3`Q!tx-!tvC!st@4Cg01:aS4E!td'AQ1k!v'%F!ti+G!t2Bg014_S4H!v/\!t9,Ig01;HS4J!s[7f<O6S4KO7S4L!weDH!web!y<+BO1S4MO1S4N!v7%O!t|+PQ!tw:=O6S4QO7S4R!tw~!tw%!#T<'8O1S4SO1S4TO1O2!tt+U!tt;>O6S4VO7S4W!y\`!t]0m!tH-X!s}mk!s}-Y!s}m6Q4S!vK0Z!t&c3`!t&'8O2S4[!t$+\!t$m!#Yq%2S4]!t,+^!t,,DO8!s$3S4_O8O8Q3cQ3gpB212!#BZ$!#BO$3i2M4__x1pB012Mi2N4__x2!s4$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__x5!s4$Qi2R4__x6!s4$Ri2S4__x7!s4$Si2T4__x8!s4$Ti2U4__x9!s4$Ui2V5__x1!#Q#$Vi2W4__p!t[%Wi2X4__p!t[%Xi2Y4__p!t[%Y!#AFI!#Qu-f;O2S4`!#P&/4a!sB&!vq$b!#M}$!sO%c!sI'd!#c=%2f:O3S4eQ1RQ4`f=O2S4f!s3&?O2!s0&AO2Q4`!s%'c!s%$!tB0!s+\12M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$YS4gf0Q1Vfe!#Wf&ff!#Pk%eO2S4h!#Q$%hfWO1Q24O2!sD&VO2S4i!s?&fffe!#c='!#[E'!#Y['!#m6%ZPfVfMf1fPfSf[f\p,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0O!#J1$!#I~$!#KA$!#L\$!#K6$!#M2$!#K'$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s>-A!sP-B!sb-C!st-D!t--!#LJ%!s+$!#L?%!s+$G!s+$!#L%%!s+$!#Kv%!s+$J!s+$K!s+$LO4!#sh,Q2;!w-%2;Q29!#l7$1C7S4jQ1sf5Q1[Q2ZO1S4k!#l'/6!#l'$E!wY&5O2S4lO2O2S4mO!#k&&4Q4mO3S4neS4oQ4n!#l2+7O!#l2+6!s7'3S4peS4qQ4p!#l29HO3S4r!s`+8Q4rO3S4seS4tQ4s!#co%8O2S4u!#co+9O2S4v!#Wd%!#j{/!|i$w!#ch/;!#\n34x!#ch5;!#[$/!sM$y!#O,N!tw$PO2S4z!tw,Q!#YZ'!#dk/!tt$!#az/fS!tt5|!tt6S!tt5}!#PES2Tf[Q3?O2S4~!tw&[!#^|'3@!#_/-]!tF&MO2S50!#^C351!#Q4D!t/%`O2S5!#\_0a!#]],53!#QY8!sc%U!ve+4i!sY,4Q3h!{x-!}v~!}v~!}v$Q!|[%!|7%!{_%4uQ4wQ4xQ!zDP4zQ4{Q4|Q!y+V4~Q!x=G!wp;54Q12!#Sm&!#Sf&!#PC%1O2S55!#Ow&!#JwYQ!#a>+u!#B>+56!#LUH4CQ4;!sf&4!#D&+!#@P<!#@H$!t=$Vf0!tB$Q1Sf1!sd$!#<+-f0fWf[O!s]%!#9G~!#9G~!#9G25Q1SQ4l!#lZ%!vO$2!z^~!z^~!z^,!#Cc'!#CfD!s%%!#\'%j!#\g/!#]M-3uO1S57O1S58O1S59O1S5:O2S5;!sZ'vQ3yO3S5<O3Q3zO2S5=!s~&5=!#]'-!|@,!#\uA<!s6&41f7!#Yl-f3!sO:!}9%;O2S5>f<!sY/S5?!#[<$!#]2'1!tGG6!sl1f4!tG@<O2S5@!sY/S5AO4S5BO4!sQ,!t$%5!t3,0!sX1C!sS/!s~$6O2S5D!tY1O4!#\e+!#Y]{AQ!#Tf%5E!#43'F!#TCCI!#\KM!#V0,!#NT$5G!t8+H!#\9]4<!s_D!#^B+4I!#]K~!#]K'A!vo$MO1S5I!ub%J!ub+K!vRL3`!#[:+!#]Xa5JQ!#]S+6Q1kO1S5LO2S5M!t/&!#YwY4DQ4V!sd\!vpF!to+S5N!#Z@:?O6S5O!tT\5F!t#;@O6S5PO7S5Q!v>[!#^;;AO6S5RO7S5S!#XAb!z7+4A!#?&,T!u%D!#\gl4T!tG-U!s}c!#Za+B!s}-V!uFD\!#4=Mg01;lS5W!u4$CQ5GO3!|y+!s$;!#B4@!#[N$!#[F$!#[>$!#[6$!#[-$!#Z~$!#Zv$!#Zn$!#Ze&Z5__x1!#Zf$Zi2[!s5$!#Zg$[!s+$W!s+$X!s+$Yi2\4__p!#\H$\!#><S1o!#KD%<O2S5X!s3&3O2S5Y!#Ls-!#[S/>O2S5Z!sE04`!#[F%!sB$[!s<&!#RN$<f=!$IR-4O2f@O!$I?,?O2S5\fB!s:%5ZfDO2S5]!s3&FO2Q5Z!s%'[Q5[!#Nw&bf=f>!#Nl2!s+h!#[u`Z!s+$[!s+$!#\%/!s+$\!#\+$f!#\+'g!#P8%fO2S5^!#\+'X!#\+'VQ1v!s5%7!#\;'WO2S5_!sN&fWfgff!#\=FQ1xfgQ5_O2!sz&f;!#\N'Tf\f]!#\PRM!{X$!#J/~!#J/~!#J/'Q1Ug03>1Q1OfJQ1MQ1WQ1~fHQ1b!s%$MQ1cQ1dfHO2O!$0q$f9fB!#\I/8!#\I$G!wg&7O!$LE$5`!#[x,5`O3S5aeQ5a!#\C+9!#\C,8!s7'3S5beQ5b!#\@9JO3S5c!s]+:Q5cO3S5deQ5d!#ZD%:O2Q2E!}O+!te&<!|>3!#Z>/=!#Z>2!#Z;5=!#Z;2!#\-SR!th%!~[%SO!#X~0T!to@U!to@!$7?+!th'!#[zT]Q50!#[b&f]!#[l+!tk$N!xm%!#[~&_!s=&OO2S5e!u/4!#[{Ib!ux2c!so,!#[u>W!s]2XO2S5!$G+'!#8,%!#WP3!#Jz,2O2f1!#KE-g!#Jt'!#Dj@W!s+,4Cg01<OS5h!s~$!#W_$dO2S5i!#<1$3S5jQ3aO3S5kQ4EQ5k!#E6&!#<&ES5l!#:E&X!|w'bf0!}B&1!}B+S5mQ5mO3!xd$!#7`%S5nf0fjQ1M!#W[~!#W[~!#W[9:g01=US5oQ10Q1@O1S5pQ5pQ1R!vD$?Q5pO1S5qg01=oS5rQ1OfKQ1a!#4y2I!#4M$s!$Bg$1Q1{O4g01>oQ5pf0O2S5t!$``%2g01?QS5u!$[9$!$^R4IO3S5vO1O3O2i2]2bs!x-$]O2g01AhQ1j!$Yw,g01@NS5w!s<$S5x!{,%5xQ!$ZP$Q!#l0$HQ2]!#6]/:!#6]$IQ!$`]$S5y!#63,5yO3S5zeS5{Q5z!#6Y+;!#6Y,:!s7'3S5|eS5}Q5|!#6\9LO3S5~!s`+<Q5~O3S60eS61Q60!#4u%<O2S6!#4x,=O2S63!}J0!#@+3S64!#4~/?!#j/365!#6r5?O2S66!#j2167!#6xSTO2S68Q2EQ5!$LI%S69!t_0W!t_5:!t_05!$UM26;!#6eV_Q5eO2S6<Q3L!ua0PO2S6=!#6d-aQ2l!vf5>!#6]J!$Vr+4h!#ju'6?!#6Y>Y!#6Y1Z!tM,S6@!#kW~!#kW~!#kW4!|<%!{p%!{@%62Q64Q65Q!ysP68Q69Q6:Q!xzV6<Q!x:G!ww;6@!#LX%!#;02!#kPD!#TP:!#TM83O6S6A!#l,Mp!#Qa+6BO7S6C!#QDH!#l2-2]!#l2K!#P$%!#O]%Rf1!#l@%pO2O2S6D!#lE$2]!}t0!#;r$Wf0!{_&jO2fjfaO!$KD$!#lU~!#lU~!#lU7!~$%HO2Q2_O2g03?>fJf:!#9Z/;!#9Z$JQ2KO2S6EO2S6F!#8U'9Q6FO3S6GeS6HQ6G!#9]+<!#9],;!s7'3S6IeS6JQ6I!#9]9MO3S6K!s`+=Q6KO3S6LeS6MQ6!$is%!#9M$NQ2EQ5Z!#4D%!#8Y/000S6O!#7k/@!#7k4P!#9L5@!#I@2S6Q!#9ISUO2S6R!#;L+V!#6:'!#8x/!tt$S!tt0X!tt5T!#9a0!$fR26U!#9aV`Q6!vb$VQ5!$kL'l!#9W-bQ2o!#9W4W!#9WJe!uh,^!#8u+X!$P\9>!#9P/[!#9P-!$6WK!#qi2l!s+$o!#qr%57O2S6ZO3S6[Q!#qI+6\!s^&6\!#qIW:Q!$Nc;!$ND,!$N:$!#oD&!$L`1O4f1Q49O4S6]!#o$Y!#lLO!#nCOmO1O2S6^!#7['_O8O8S6`!#m4Y!$JyP!tF-aO8S6b!tDD!$J=BQ!$H|D!$#=,!sj;!$GoDW!#g}d!$E1D!$DOD!$CoD!$C2-!#n{;!#=vK2d!#=1+7!#gG~!#gG2!#>#%B!#g%+!#3=J4aQ4dQ4eQ4fQ1Vf4!$'u%RQ5Xf@O2S6c!s3&BO2Q5X!s%&!#fU$<O2S6dQ6d!sI%Q1Vf<!uz%!#65/!s+b!$BEm!#e<$k!$rq$6eQ1Vf!$'o%fkO2S6f!#7\%hf]!$BE0\O2S6g!s?&flfk!$BEG\!#du%Yf`fafb!#duR!#@K$!#BO~!#BO~!#BO1Q!#AU$!#A1$!#@Y$6NQ6OQ6PQ!#?HO6RQ6SQ6TQ!#>7U6VQ!#=YF!#=>:6Y!|^B!#<r2v!$eO0sO2S6h!$/=$6i!#<r%!#<f+!#<dK9!#<;&!s1$!$//0!#<v'9!sa043!sQ/!sh,5!s1,6!ss1O!$dQ/!tH&!tX<8!sc5S6j!#=fB!#<6D!#6y@O!#M++!%6m=!s%~!s%=26!%8%+!s$sS6k!s,%lO1S6!$[+,6n!#;6C!#;'^!$_U+6o!$+;\!$^B;;O6S6p!t#F!#>z~!#>z~!#>z8g01=2S6q!|f$aQ1=O3S6r!w0+s!#?06!#?&uW!#52A!#NC%q!#M#0tQ1Sf8Q6mO2S6u!#}U+2O2S6vQ1Vf!$pB$6w!#?<$4vf<O2Q4v!s%&!#?/$!sH$xQ6x!sI%Q1Vf9!%0<$6y!#?2]!#>xZWf0Q6eQ6gQ6f!#>%IlfMfR!#={V!#<a$!$YD~!$YD~!$YD3!#m2&0PlS6zfJg01GUS6{g01H3S6|g01I:S6}Q!$z}%f:O3!s2'O2O2Q6EO3fHQ!%VG<Q1F!wO,1KQ1MfIO:!#oP&>Q1YfJ!%P7&sQ1^O3S6~O2Q1a!sx$!%Oy'!sS4[Q4SO1S70!s[%71!s[$g01C^S72!s^@@O1!s[&3!t8'ZP!sX@T!sX+4!sX&1S!sW?1AQ1fO1!s\+5!s\$Q1b!v7$g01DjQ1F!vb$1S76!so>6!so$S77!sr+8!sr-P0g01F@!sr-9!tc@4@O1S7:!sr+;!sr&KO1S7<!uw>AO1S7=!s\&>!s\&MO1S7?!s\>N!t7+@!sY%6{Q6|Q!yf,!%@q+!ym/1S7A!u=>BO1S7B!t#&C!t#%!sc'1S7DO3!s^536!sV&E!u2&sO1S7FO3O2!s$3Q5oQ1D!s%$Rg01IfS7GQ1Og01JiS7Hp,2fxfL!s~$=!#@V,A!s%7!#?K05L!#>[57I!s51J!tw&KfQg01KjS7LO5Q!tF'0!tF4!s%'!sn3M!sn&NfQQ7LO5!vo&N!vu00!vu']!sT&OO2S7P!#ya&!#y^&=O2S7QO!|d50!x[-!x|$R!sn&SO2S7TQ1aQ5w!%Xb$!sa$4Q1CO1S7UQ!%9O&M=S7Vf0Q3iQ7U!xS-e!yQ&!s?&7S!s/'O!sQ1g!t?&WQ3TQ7!#^O%O3O3S7XO2g01NDS7YO3S7Z!u,,!$ZG$7[Q1YfNf1O2O3!#9|$i2^1rpB112^!x}'i2_1!#<s$_O2fI!sk,LQ!#4W?MQ!#4A%Q!#4<5MQ!#4%?MQ!#3n>MQ75O2Q!#3=3MQ!~z$!~a4MQ!~F$!~>4MQ!~$$!}x4MQ!}e$!}:4MQ!||$!|o1MQ!|a$!|Y:!se/N!v/?N!v/AN!v/@N!v/:N!v/:N!v/:N!v/:N!v/:N!v/7N!v/=!#3`-Q7GQ1O!~6+PQ7KfUQ!~J27N!s:&!tG&!}s-!}[5AO2S7\!}[3!};,!#nx1AO!%]m$3!|d$!|''!{z%R!{z/!{u1!{p+0!ui,P!xH?Q!xHAQ!xH@Q!xH:Q!xH:Q!xH:Q!xH:Q!xH:Q!xH7Q!xH>!sc/R!uhAR!uh@R!uh:R!uh:R!uh:R!uh:R!uh:R!uh7R!uh;!{0>TQ7KfY!{06Y!{0LE!t3$!{,IE!{,>V!{,QT!w~AU!w~@U!w~:U!w~:U!w~:U!w~:U!w~:U!w~7U!w~<!sa/V!uG@V!uG:V!uG:V!uG:V!uG:V!uG:V!uG7V!uG9!zE>XQ7Kf]!zE6]!zE@5s!z6:5v!y}<Z!y}QX!w=@Y!w=:Y!w=:Y!w=:Y!w=:Y!w=:Y!w=7Y!w=:!s_/Z!u#:Z!u#:Z!u#:Z!u#:Z!u#:Z!u#7Z!u#7!y<>\Q7Kfa!y<6a!#4[KM!t3$!yK96K!yK<^!yKQ\!w+:]!w+:]!w+:]!w+:]!w+:]!w+7]!w+8!s]/^!te:^!te:^!te:^!te:^!te7^!te5!xi>`Q7Kfe!xi6e!xiLQ!xi>!#:F2Q!#:F=b!xzQ`!v{:a!v{:a!v{:a!v{:a!v{7a!v{6!s[/b!tK:b!tK:b!tK:b!tK7b!tK3!xF>dQ7Kfi!xF6i!xFLU!xFNU!xF>f!xFQd!va:e!va:e!va:e!va7e!va4!sY/f!t1:f!t1:f!t17f!t11!wj>hQ7Kfm!wj6m!wjLY!wjNY!wj>j!wjQh!vG:i!vG:i!vG7i!vG2!sW/j!so:j!so7j!so/!w6>lQ7Kfq!w66q!w6L]!w6N]!w6>n!w6Ql!v,:m!v,7m!v,0!sU/n!sU7n!sU,!vZ>pQ7Kfu!vZ6u!vZLa!vZNa!vZ>r!vZQp!uk7q!uk,g01Nd!&8k2!&9D8Q!&Aq%1P7!&Aq'7]Q1Q!s?+QP!#fG%2S7^!&C1$fxfwfvp,1AfpOB!#d|$RjS7_Q1Ofw!$nJ%!#cN02Y!#cG+`O1S7aO4!wY$!sZ'1S!sY1!#e:&7`O!#d+,O1S7b!s`%!$BH$7]O2S7cg01T7S7dQ1Ofx!uY$Q7]O!$XU%!sT,1QO2S7eQ!sO,P0Q1Q!sO57^O2S7f!sO-WBQ7^!sO/!u0&!v0$[Q25O1S7gO4!s>,J!s>$2O1S7hO4!x>'!~v'!sM%!%|K%!v+1!&2V$!u^'7c!tT&y!uN7!uC+y!uC7!u8+y!u8=xQ1IQ!u0-xQ1JQ!u$1!|S>uQ7Kfz!|S6z!|SLf!|SNf!|S>w!|SH!u[%z!w>7{!w>9|!w>@|!w>@|!w>={!w>2{!w>6!sS+|!ti9}!ti@}!ti@}!ti=|!ti2|!ti3!y#>yQ7Kf~!y#6~!y#Lj!y#Nj!y#>{!y#N~!w#8p+01A!w&?!sG'!w,<!sG'!w09p+01@!w31!s9&!w62!tb2B!tbCB!tbCB!tb@A!tb5A!tb1!xp>}Q7Kp+01C!xs5!s=,!xvGn!xvNn!xv=!vp$!xyI!w%-D!w%CE!w%CE!w%@D!w%5D!w%2!t?2F!t?CF!t?@E!t?5E!t?/!x@=!yF$!xC&G!xC9G!xCLr!xCNr!xCAD!xCI!va-H!vaCI!va@H!va5H!va0!st2J!st@I!st5I!st,!wUAF!wU&K!wU9K!wULv!wUNv!wUAH!wUI!v>-L!v>@L!v>5L!v>-!sQ/M!sQ5M!sQ'!vgAJ!vg&O!vg9O!vgLz!vgNz!vgAL!#:VL!tr%!us4P!us'g01UCS7ig01UdS7jg01VlS7k!sN&Qg01X2S7l!tE$g01Y6S7mQ!$Lp$12Q1M!s/%!t5%!s1$f}!s9,N!s1,!sO&f|!s`'vf~O1!s3&!uy6|O3O1Q3TQ1!vS$!s$1g01YSS7n!s0$ZZS7og01[]S7pO4S7qO3S7rg01\aS7sg01_1S7tg01`9S7uQ7ug01]iS7v!&5y3!s%L5:O1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;g032ng01cQS8<Q1dO1Q!u'%!sF%=!$<8$S8>Q8<Q!#NA$!$99&!$5$$8?O2S8@Q!$MJSA!s%?2\!#N00!s$ES8A!s,%B!v^$zO1!u$$TO1O4S8CQ3iQ!z9$dYS8DQ7Yg01ea!sI'!sQ/E!sQ%Q7sQ8>Q1sQ1{Q!x658=O1S8FO1S8GO1S8H!tK%IO1S8JO4S8K!sm,7tg03@ZS8LQ1pQ!y5$Q7uQ8;g01aAS8Mg01bIQ7vQ!sr%Ng03Abg03BjQ6}Q8<!$97,8O!sN$!tG$PO3Q8O!#8C$!&Kr$8MQ8J!s3&S8Q!uM$[!sa&O2S8RO2Q!ww%SQ!vG9T!u,&!u}/7tQ!u1%8Q!sf+U!sf:V!v\-Q!tK'!sO+!yq&!vD$WO1S8XO4S8Y!tB'DQ3eg03D2!w^7ZQ3TQ7jO1O3S8[O3S8\O3S8]O3S8^O3S8_O3S8`O3S8ag01o7S8b!#3i&!&r<+!~\+!#4d%sQ1!%3|/!s=$!vq+fAf1f0p,6Hrng_S!s/'L!s/'Dg020MQ!#5U$1Jg021lg023Bg024X!&jxZOBS8cp+01I!$y3/~O1Q1x!#5J$!$b$$}!xV%dO2S8eO!$x5&|Q8eO3S8feS8gQ8f!$y='p+01@!$y@,~!s:-3S8heS8iQ8h!$yC8!vf$O3S8j!sf'p+01AQ8jO3S8keS8lQ8k!$wZ$!s@$O2S8m!$w]'p+01BO!%-t/p+01CO2S8n!$NU0S8o!$wm-p!#BD%!$wp08p!$yf4!sP$O2S8qO!$w}08r!$ylRp+01YO2S8s!u80Z!u85[O2S8!&hM28u!u83\!u85v!u89\O2S8wO2S8x!u;1y!$z:Up+01d!t&,T!yG%z!uH,!yR${!tR3U!{h%!$z^%p+01f!sC,VO2S8|O!$k_1S8}!$znIp+01iO2S8~!vj3j!s{,S9!%E2>p+01^!wR5_O2S91!si,!%E55!$b5$!$b&+!$Yb9<!$vQAaQ3`Q5i!$qV'!$Y::Q1RQ2G!tv$sQ1dO2O2f!&Tq$!$kQ~!$kQ~!$kQ2!#3i$!#3?$!~a%8mQ8oQ8pQ!},P8sQ8uQ8vQ!{NV8zQ!z<G!yi;92Q5lQ5nf0p+021!%H`~!%H`~!%H`<CQ5oQ!%HS-5qQ5r!#;c%R!#Jd$g01n3S93Q!#HW$MQ!#HR:P!#H4%~Q!#He2p!#H]+!#Hp&Q1vp!#9X$!#HU<}!#HU>Q7nO3Q7oQ7pO4S94Q8@O2Q8BO2!#?=+O4Q!%J%+Q!%I|%93Q94!#>~'2O3S95!#L&%]O2eQ!#KF+Q7qQ8CO4eQ7!#@I$rQ8EQ8`!#;N&T!#;7&Q93!sR$!sz'S96Q96O3eS97!sv3EO4eS98!sy-KQ8_fu!wPF!u1'>!#C^&!%Li$!uZ=JO2O3!uR>K!uR1TQ8^g00[fS99Q12Q8d!sy$!tf=S!y8'2FOS9:Q1x!#Ak&!#An%f1!#7&$!%RJ$9;!#94$c!xk&AO1Q!s:%S9!#Ef+2S9=Q30O!${\%!#E,$9>!xKI1TO3S9?!uj,i2`1z!s3$`Q!uL%!tp1Q8dQ!tf/f~!tc-@!tc/A!v'IQ9:f1Q!t~>!tl/!tg%S9BQ!#Ei?f|!#GW'9A!#EQCQ8c!#6{~!#6{~!#6{1!$m&$!%GF3g!%7$CD!$x@`CQ3`Q!%}k+9C!$q9E9C!&[M%!$pCE!uO&!$o'$0O2S9DQ1Vf1f!#`5%!$o:&3!#B&2pB!$n,+f0Q1Wp+01_p+0!#Z:$cO!#:7$!#:=~!#:=~!#:=1S9E!{/~!{/~!{/4!#EDY!%>DE!%#~+!#4U%!&&E&!scA9F!#E~M!#Ie%!t2'Q1V!#Tn+!#F8~!#F8~!#F8{:!#;5+GQ2E!#I[&TQ9;!#KF+H!s/'I!#Ou-Q1s!#Os39!'9&0!sk,!#Oc%9K!#QZ8[O2S9L!#QZ/\!#M-4]O2S9M!#Nn19N!#QZ2^!te5O!#QZ8^O2S9P!tr3Q!#QWYfQ8|O2S9R!u;,fO2S9S!tE3WO2S9T!#QP1h!sF,XO2S9!''j49V!#QPMkO2S9W!v`3!%`n,S9!%78,9HfH!'&o$9Y!~l$QQ2PfO!s9&Z!s},a!w\5b!sz/[!&@_Rg015cS9\Q3y!%83,yQ3w!%7r%O!%8Q&!sJ6v!sJ-!&vP,9]!%8E743f!&?2@5>!%8J15Q5BO4!&?pJ0f8!sd,S9^!&>c,47!&@413Q5DO4O4S9_!%7w~12Q4[Q4E!%sL&]Q5GO3S9`!#>k'a!%3yY!%OYN!&<:%9b!tD+cQ4VO7S9d!tLZ5FQ5OO7S9e!v:`!tv/77!%8B+9f!s}m:!s}-g!s}l5I!s}-h!s}c!&7^'2Y!s}-i!s}l1e!s}-j!s}+!sf@!%{D-!&8<+h!s5$GQ!%8%+5Q1!'VG&O3S9kO3O3!sN&4]Q!s6%S9lQ9FO3S9m!{s,!s{3iQ4[!sS%n!sS$!#?S&!%P{~!%P{0Z!s+$!&920!#6ML!#;$$63!#9&0o!#jC%4Q1bf3f2!#VA$pQ!%Q7$>O2S9qQ6c!%Q=+!%Q3%X!s|$!#Q3%f9Q1cf:!#Q1+f;!#Q+'r!#BI-!sS+Q1d!&/%$S9s!sG,O3!#J=1!s+M!&88sf0Q1Vp+02!%mY$S9t!s6&3!#:y'2!u6$uO2S9v!#;6+cO2S9w!sP$!se%!%:jEp+01b!#VF%d!#of&23Q9wO2S9xQ1MfPfTp+0!#o0$i!%;8RGS9y!zC$4i2a!'8d%!#Dx$a!#Df,H!#E8,!#Fd~!#Fdci2b!u;&!s=%b!s+$!uA%!#N21zOCQ1xQ9AQ30O2g01hAS9{!s6%!#GA_9GQ9IQ9JQ!#F219LQ9NQ9OQ!#DVU9RQ!#CKF!#Bx0Q!#Bq,Q9ZQ!#BB&!&DkN!s%'!%iG8!#dP$nQ18!#=>$|!%Sc%7!z\$}O3!sU%g02;PS9~!s1%<9S:!tL%dO2S:1Q6ZO3S:2Q6iO3S:3!%j,&:4!#CF,!tD$!sh$Q:1Q!t%,!%T|&rO2S:5!%T|$:6O3!#Cu0!sP-7|O2!%k\87xO2O3Q5;!#eO%!#DN$S:7!tU&!s/,4!#Dc-O!%kiN?!#Cy+!&^4,S:8O4!sB+5D!s1+!&7m$=O2S:9f?!sW/:O!':H/!s+-46!sP/!s205!t\:!t5%?O2S:;!sW/O4S:<!#FEC!u-+>!#FE/:=!&_:5!t@1>O2S:>!t@3?!&a;-!t89@!v'1@!u^1!sm%A!%n~Y!&^CD6_!sH+!&]^H!%n`[!&\%,6aO8S:B!#B8_!&[Z%!'8d':C!suaMQ4EQ!#J1+:!#bmC5N!#JS}!'1i&Q5RO7S:E!t9Z4I!%Xa:BO6S:F!%XaD!vSC!#F\+!$7l$9!$3d%:!#e`':H!u3Z!&]o<CO6S:IO7S:J!v7[!&]o;DO6O7S:K!v7a!#G|3:G!#7-$`!#I'/2\O1O3S:L!vK+M!uGD!zWD!#MwD!&_CD!#NAK4N!#LC+:!{xD!#Le,!ti;!&^f,!|M\9m!ta+O!#e&Am!wY$!%^S&!&^}>O!#Li~!#Li/i2c5__x1!sw%ci2d!s5$!&^s$di2e!s5$!'<>$e!s+$!%wG0B012\S:P!#AX\1qQ5\Q!&_:=AO2S:Q!#M{/:RQ!&D~&!sE%S!s^&!#N9$>f@!#xG&f@Q1bf6f5O2O3Q:QQ1RQ1ofE!#pW$!t/%DO2S:TfGO2Q1VfD!&_i0CO2S:UfJ!s:%:UfL!#_w%bf;!#N5%CO2!&6;%Q5XQ:T!s%&!tm%!t'$VQ:V!#jH,!#OK&BQ1cfCQ9;O2S:W!#ON$D!#OZ'!#kz':X!tA%:XQ30!#rQ5!s+~!s+$!#Oplc!s+$d!s+$e!s+$!&a<5S:Yf0Q9tQ9!%e0$h!#O&&24O2S:!&89$!#O?'27O2S:[Q9w!sP,p+01bp+01c!#PC,1W!&a=H!t$+!#P4$<fPf1fS!#P:$\p!#vN&`p+01f!#PN-4HDC1!s,%0!#P\RU!~3$4!#N3,!#PN~!#PNu!s+$!#PC;O3O6Q6zp+01N!%^'3f}!%dk0S:\frO6!$-nMS!$&&<!$10>T!$103]Q!$0G/VQ8\Q!$-iPQ!$-d$9<!$,x$!$'mO!t9&9@Q!$'vFTQ9@!$'qG!#{k~!#{k~!#{k~!#{k2_!#G%&!#e7E!#{[P!'u|,!#{Q~!#{Q~!#{Qz!#[6~!#[6g!#@JE2Q!#uQ,!#s`f!#r}D!#qyD!#qZD!#p}D!#IOD!#okD!#o6D!#nYJ9l!#m\+9nQ3_!#mC~!#mCx9oQ9pQ!#li=9rQ1bQ9sQ1T!#k~~!#k~TQ!#i`&!s+$!#@,~!#@,~!#@,>!#iG$@!#=J%{!s1%!#iB~!#iB~!#iBK!zuH!s%+!#gy:5;O3S:]Q!#gc35;!#g2,^!#j#89|!sf&_Q!#i6,`!#gV&!s/+^!#g_;!#c5D!#6rD!#aTD!#a#D!#`R}4IQ5R!#^|D!#^:^!#`+F!#]t<:I!tlF!#\[~!#\[M!#[~~!#[~Pl!#EJG9l!#[{Q!#;E~!#;E'c!s+$d!s+$!#[\5S:a!#3lY!#[>-@O2S:b!#:|-!&S{+@!#XS&!#[+%=!+Y4$!s2$?Q1bf5f4!#[8$b!#Zi+BO2S:cfD!#[-$Bf>!#Zr%Q!#[A$!s0$I!#Z|'9Q7\!#Zu&1qQ:c!s%&!tO%!sr$dQ:d!#Zu1f@Q1cfA!$'?,B!#Z~%eO2S:!&Sb%:f!#Zh~!#Zh0!#Z\~!#Z\/S:g!#ZV':Z!#Z/{!#Z,2!#Z$pR!|<$!#Z$~!#Z$~!#Z$H!#YWSU!#YWXV!#YW0YQ8[!#YEO9=!$_tA!$fR5~O3O1S:h!$bv-!s-$`g011Q!#YK+!'?o&|Q9Ap+01@Q9EQ9zO:!v=UQ!#f+-O!$gDGX!$dhAY!vY1!%#i'Q!$fo4ZO4eg025o!sS%O2O6!s$1g026PS:i!s\/!%%-%CQ8aO3O4S:jeQ:jg027W!sm$!t1'RQ94!&8|%j!tU$!s/%!%%o'!%&T&!%'<'!%'N+K!sA4C!%&#+!s$1S:kf0O4Q!tr+RQ94Q:kO4S:leQ:lg028eS:m!vj$>!%88%!&3^$S:n!%bV3!sD&OO2S:o!%9b1!uy$O!%9e%S:p!s^6WO2S:qQ1ap!%$2':r!sN5!&;q%lQ1^O3O2S:s!sY&P!sY%t!sY<n!sY+u!sY&O!sY%v!t\6CO2S:wQ7DO3S:x!sG61O2S:yQ1aQ8B!sm%zQ2HO2S:{O2S:|O2S:}O2S:~O2S;0O2fTQ:mQ:pQ;0p+01J!s4$rQ:~p+01I!s4$tQ:}p+01H!s4$vQ:|p+01G!s4$xQ:{fL!s1$zQ2Hf!uw$4!s$/!ts,:n!~#$!$r;&N!$r;;Q!s1,@Q!$rQ2p!%<0,!$r\%!$lQ,!s6%:h!$r$H;1Q8;!%?S2!y<%93Q;1Q8>!sD4q!sD-P!sD4s!sD-N!sD4u!sD,7vQ8HO1S;!%@{3:w!sj-O!sD4y!sD-<!xT$S;3!sL&2HO2!s$/S;4eQ;!~q$9@Q;1p!$ur'1!$8U$:HS;5O2S;6g00GJS;7Q12Q;5Q7=Q8;O4Q3iQ;6Q!s=+1]Q8>!s=6gQ8P!s=6lQ8N!s=6nQ;2!s=57BQ8O!s=60Q;3O4Q3TQ;6!x?3S;8O3S;9eQ;9Q:m!vE$!#B^$MO2S;:Q1VQ1MQ2_O2S;;!#wq%!$[$,RO2S;<!$Di$1R!$sF&!+~=&2ZO1O1S;=O1S;>O2S;?O2S;@O2S;A!sq3AO2S;B!sq&AQ1uO2S;CO2S;D!sQ3QO2S;E!sQ&Q!&Zu$;FO2S;G!sQ3PO2S;H!sQ&P!$Fj$;IO2S;J!sQ/!{h&BO1O2S;K!#ul+B!#ul&;LO2S;M!s[0!#;y4!}%$O3O1S;NO2S;OQ1VQ;N!#vl$;!t[$Q!#3V$;!vY$SO2S;TO2S;UO2S;VO2Q:mQ;:Q;;!#BR%!%8K-!t_'!$^q$Q!$Hc+A!zm'WO!%7=,@Q;WO3S;XeS;YQ;X!%8Q/C!%8Q+!s}$!s=-3S;ZeS;[Q;Z!%8T<TO3S;\!si/DQ;\O3S;]eS;^Q;]!$cf+DO2S;_!$cf/EO!$_03!x/$`!$a+1;a!$cf2G!$cf3;b!$cf8GO2S;c!$cf1;d!#\\0!#qT-!#\h$!$ex6\O2S;e!u80!+ta+!$dr/!u'$f!u'3_!u'5g!$gR01!tv3h!$e^YgQ9!yg$i!ty,gO2S;j!t8'!z$$k!vK'!ya$i!vS,YO2S;!'FG4;m!$eTMlO2S;n!xN3mO2S;!+68'S;p!#_A$fFQ3FO1!#tO0!#mKK!#^H1:2!#_923vO3Q:6!#5C$q!&uvS!$Ed$7f;!$EX,!s2/!&uv,S;rf;!s^13!s7+40!s]/!sk%!sP/1f5!sp/s!sF+5>!s_/S;tO!&vFH!t-26!+[+/;u!t\1O!'}BE!#p}Ec!sHC!#Z<@b!$?;,;O2S;v!#Zt&!#_4YUQ4QO7S;w!sgZ!$;SK16Q!+S]$S;x!$9x&;y!$fd$;z!v4`!$?84;vO!$?8%!$>}'!uVD!&u6~!&u6X!uk@!%'[$!uU+!#`'~!#`';!#tDQ!#7s$5X!#640{Q!,=Q$;f8!#As$4`!#^h&4`!$:z$VQ1bf5!$:\%!{]$|!#^h&!+P311Vf;!,-N0!s+_!#]af!$b'+!#]@$9wp!#]3%!#]-RMfMp!#\s&!#\n6!+Owh!#[/$!%C?~!%C?v4Q:mQ;AQ;V!s/$<Q;@Q!#CW$!#C&$!#BL$;_Q;aQ;bQ!#@p2!$3L?;eQ;fQ;gQ!#?VU;iQ!#>UF!#>#&!$3L3[!'XbsDQ6A!#5d-D!'W5HS;}!'W8'Q9Df1O2Q4b!|84WS;~!$jV'4Q1WO2!s0$p+01nO!'W3~!'W3~!'W37!yvO:Q1sQ;>O2S<0!,3&+;>!#GF';?!#C{'<!,4X&<!,4X0;>!#GG3<!,4X0!sk,!#GG%<4!%ZaJ^O2S<5!#I3/_!#KE4`O2S<!'WX2<7!#I@2a!tw58!#KE8aO2S<9!u+3:!#IMYiQ;lO2S<;Q8~!t83ZO2S<<O!%/x0kQ8t!#I=3<=!#I=Mn!vC5!'W#,S<>!~63<1!$%R+8{!sb3eO2S<!x4,!#u&L!#IZ1!#IQ+xO3S<@!s=&6h!#Iz&5!sI-y!#]O'!#IpE!#I79!#Io-!#Gz0!#I&-<Af;Q!#Hm4!s+441!#Jk:S<B!sA0!#IIA0!#II/<C!sq1D!#ILj!#GdD!#F`D!$%c:O!#D5F!+E3+:O1O2S<!+Hy&!$cKbW!xb$v!#H$+<EO3S<F!#H'1S<G!t6`!#JG$!#L;'S<H!#H}~!#H}~!#H}@!$cf-;=O1!+?@A!#I5~!#I5,B!'VyN12Q;{Q1RQ1qf<O2S<I!s3&>O2S<JQ1Rf@Q1Vf3f:!$#x$VQ1bf:Q;|O2S<K!#I+2!#I//!#:_/!s+_!#I/m!s+$Yf0!#8B'!+<i$Vp+025!+=P&p+026!%+D+5O2S<LO2!#8#+fO2S<M!sM$!s_&WQ1M!%+GI27fPp+01kp+01lp+021!$#[`!'WJ-!$#[-!#Bl~!#Blt!$#[<!#J+$DQ;U!s/$BQ;C!#J+~!#J+~!#J+3!}[H!,=H+Q!'kfD!#:~D!'i:-_O!'d<~!'d</Q4!$1W>!%5sQc!'`e$p!$18&!%5]X!#S<:!#L0~!#L0{p+01E!|;&GQ;T!s/$EQ;F!|;~!|;~!|;3Q;}Q;~f0Q9v!yE'1h!#Q:~!#Q:~!#Q:d!#5+~!#5+f!#4~?!$NK1xQ!'e`>!'cIf!'_{[6pQ!'_NaK!#h{~!#h{{6s!#F>~!#F>'!#hAK6tQ6uQ1Rf;Q!']],=!']]-!']S$6y!#E=~!#E=7!#g:/!#E-'3O2Q9wQ9u!#:vN23!#g<$Y!#:r\!#4B$!']c~!']c~!']c4:mQ;JQ;S!s/$HQ;I!#:m~!#:m~!#:m:t!y7$!xZ$!#:m~!#:m~!#:m~!#:m~!#:mIQ!#kyW!+DF,6B!+ClO6!%{v$Q1p!#dz/!+C[1p!%Vo%<N!yW~!yW~!yWE!~\&MQ;R!s/$KQ;L!~\~!~\~!~\<:[!$V`+p+01_!~a~!~a~!~a~!~a~!~a~!~a%!#E':!+P}M2!%m},<!,%1-<O!+PHY!-:=$!#3h$27!#3h>!zY,O2!ze~!ze~!zeJ!#3o%QQ2H!s/$OQ;P!#3o~!#3o~!#3o91V!$HK9bO3O1S<P!+;q$<Pp+01Z!#44~!#44~!#44~!#44~!#44~!#44g4!#44,Q!#44-Q!#44Z4!#44,4!#44?<P!zW~!zW~!zWEO4!$]S8!$S5%g02<bS<R!$]U%O!$]U;R!s1,AQ!$]k6!$]`,!$]v%!$R{,!s6%;N!$]XH<SQ8:O2S<!%>Z%<!-Cx$O!$X8/Q<RQ<SQ8=O2S<!,Wf%<UQ;?!sO;FO2S<!+\Q%<V!,RB$!sO8GO2S<!+{i%<W!$tv%!sO7HO2S<!%Q1%<XQ!-U{,!sO2IO2S<!+m0%<Y!#;e'!sO5WO2S<!&cQ%<Z!{$'!$^@3<[eQ<[eg02=fQ<SQ!$^;%3Q1!sD$\Q;7!s4%Q8:Q2_!$\n$!s=0=Q;?!s=6FQ1uO4S<]!s@4GQ30!sW6HQ1!wx$^!s@4IQ27O4S<_!s@4WQ24O4S<`Q3TQ<\O1S<a!x}1S<bO2S<ceQ<cQ1^Q2HeQ2Heg02>o!zh&P!zh<S!s1,BQ!z~7!zs-A!zh0CO!&XZ<!sT$!&X]KQ<aO2S<deQ<dQ:mg02@8S<e!$lk%V!u:&Q!u:<T!s1,C!uP8R!u[4!u:&D!u:BB!&ZqL<fQ;7g02A@S<gQ3dg02BFS<hQ8@Q8B!$b0%!&x&%<iO3S<jQ7YO4S<kO4S<lQ1RQ!uj-!su$Q!sp$Q<h!&wh&dO3S<m!s^&nO4S<o!s^BSQ8BQ!t>%p!s^&qO4S<r!s^BU!s^,s!s^&tO4S<u!s^B!&v&,sO3S<v!sc&wO4S<x!$ao$<yO2S<zO2S<{!$ae$!#F\%!%RN$!&tv3!&l\$<|!&E~$<}Q9>O2S<~!$y{$!$9&$bQ<~Q<iO2!%<d$!$bQ1D!$bQ'SQ8nO2S=0O2S=!$av1=1O3S=2eS=3Q=2!$bJ/E!$bJ0D!s=-3S=4eS=5Q=4!$bJ<VO3S=6!si/FQ=6O3S=7eS=8Q=7!$>'+FO2S=9!$>'/!%b&$!$:&/HO2S=:!$;c1=;!$>'2I!$>'3=<!$>'8IO2S==!$>'1=>!$A`58?O2S=?!$A`+8?!tn+!wa$=@!t^'A!s/'B!$Ac/8!,&m4=C!$b+0!sn$D!t[1Eg02FlS=F!y;6]!xy%sO2S=G!%Xx$!sp%=GO2Q=D!s~'!yw7_!sb+!s_$!vs1!$C&Ja!,;s,p!&G=$!v2'w!sx3!wj1d!,=cDp!&u9%=H!wg1!$BiYlQ8wO2Q;n!v4'MO!$BY0nQ9P!v#4!$BVK21!ur,u!sk'!#Gm-fJ!$d`$=AfM!&K&$=IQ2PfP!s3&JQ;j!{W3hO2S=K!$B[3!%8bM!$Bd2}!$Bm26hO3S=LQ:5O!$BN+!#ur1!+rX$9O2S=M!&-?858O2S=NO3Q6ZO!$C>4!$f2N=!$AF,=Of=!$Ao+=!$ea/!+]:-=!sk13!s7+5>!sv1P!sS-;s!sM,@!sM1Q!$f,I!sq+u!s1+:9!tv1!$CWH!s=:!$@0E!&C^-!$AL-;x!wN%aO3S=R!$bPI!t>F!&E[/A!&E[+=S!t24DO8S=T!,dZ~!,dZ+!$fsLA!+w4&=U!#P\&=VO8O8S=W!txZ!$ja,!tVC3`Q!tF-XO8S=!-:Y`9bQ4E!+x0,=!#|rD!#T99_Q!,bu]4PQ5P!$$2^!%N^F!sd:;y!%N<G!$I8~!$I8~!$I8<!~`/4C!#Xu%8BO2!$I;7S=[!$&+~!$&+%!%LX:!&%&5!#:nV!#G\'1bf6!$kE%7!#@Y'!#A+$6v!#B`&\!#?c/5\!#=q-S=]!%L{+!$I\'!#F'$f=f>!%3E$5\fAO2S=^!s3$ZfC!#TE$5Z!&%6&5ZfGO2S=_!,a>,!,aA3>!#I,%!tN/!s+n!$Jzf!%Kf-!,aN:p+02:Q1!#XH$p+028!$K4-9!$K4+8O!$M~&hp+01j!+{K/p!'8R$!sB,!s7$!sh$!sb$!t4&!$KQG!#FZ72:!#FZ0fLfQf1!%L^$fp+01np+01op+024!$KuYO!|6$4i2f!&Nr%!#_i$!-h2$b!#_W,!#aI~!#aIn!$L$-!u<%!#a[/g02G]S=`Q!#Q@%g02H>S=a!|=%Q9>!'']$=bO1S=c!s<&!#K;4U!#Kw,d!sC$cQ9>Q9:Q=d!#KM%Q1x!s3,!%l2&Q28!s;'Q=@!#^S+!'-L+!t3-V!t3-e!#Mk%!%V3%=f!#L[/g02I>S=gQ!sN&Q1V!uA&2S=h!t5$!s7%!t57WO2O2S=i!t8&j!t8&k!#Jt$=k!%nC$!t8-eS=lQ!sN&Q=b!vY'!#N[6X!t&%m!t&&n!tl&T!v-'g02JKS=oQ!sA'!su+!ty8Y!su%p!su&q!sZ&q!v}+9:Q!s<'!sj;Z!sj%r!|e,Q12Q=`!sB$!~7,JO2S=!t4$tQ!y5+=s!u2$O1!#Ua+[!xl&!s_+KO2S=uQ9:!sD%=!#eS%x!s5/!t~'S=vQ28!s@,S=w!#MP%=!,3;%!#O>-\!t3,LO2S=xO2S=y!y#&yQ=x!wm,S=zQ=g!s[%!sN%{!sL$x!&#l%!'}5$!st'MO2S=|!t4&]Q=|O2S=}!xn&}!xn0S=~Q=l!sN->!#9`%Q=|!v:$!x|+p+01^!t2,NO2S>1!xk0S>2Q=o!sN%>1O2S>!sd'>1!sr/!tf%_!sr,OO2S>4O!wF$_!st,5!tD&_Q>4O2S>6!sc,`!sc,P!xn$>7Q12f<Q20Q3DQ!-{r$!}n&=@eO1S>8!wE+f7O2S>9Q1Vf7!sK&S>:!#]=2SO1f!u;$;O!#[p,QQ>;O3S><eS>=Q><!#]//T!#]/0S!s=-3S>>eS>?Q>>!#]/<eO3S>@!si/UQ>@O3S>AeS>BQ>A!#X0+UO2S>C!#X3/!,Jc+9T!#\z1>D!#X62!,Jf4>E!sJ&;k!#=W,0S>F!#\e/<0Q<2Q<3Q<4Q=?Q=BQ=CQ=E!%@II21!#Z8$<N!#VQ123O2S>G!#Z;?24!#Z;G2!yD$!#Z;b3BQ3C!#D8-!#X'\=N!$s[&[!s8'L!$sd3!t'$2UO2!$sl%S>I!#iQ%!%>cQ!#WB$!#W%'!#W5<!#V104Q:9!sI%!sU4<A!#V92!$t?@!sj2!tM5!#WL'=PO4!$tI5!tG+Cf=Q!#XC&!#WSx=UQ3`!&84+S>!&Ty,H!su[!&[U+>KQ5O!-9/F!%>2e7!$u#$>!$sp'>M!#RZH!s=8g02K1!uwVSQ4E!vn,O6S>N!#PCH=R!&x],h!sr'CO3Q>LO3S>!,6Z&!vj\5R!$'ZAF!#XT0>!#V6_!%|f]:I!twA;xQ3`Q!$zWM!$yiD!#V`~!#V`v!#VZ1<iO2O3Q4;!%|=,!#V`->Q!#V\~!#V\Pi2g4__p!&Y-$g!#9XY1Vf;!#D&,f<f;O2f>!#V++RQ63f?O2S>RQ=bg02KU!#>J&S!#Lu-f9Q;|O!#QK%!#Lg&f3O2f?!#LU,1RfBQ1V!-8I&!t,&D!s0$fF!s@%<O!#Sb&bf<Q7Q!&XF,!&:p/S!sG%!#xn'!#>/-!s+b!#Vn~!#Vn%!s+$g!$P5-!#vn$p+02=!#Vt%SQ1TfM!s=$f!#E]$Q1SfM!wv$f!#pT,nO2fM!s_$!sn$!${/LfUfQfLfZp!#WG&4!#WL$!%EuXN!{d$!$8D$!#UC~!#UCci2h2H!&M;$hi2i2r!}t%ii2j2q!s>%ji2k2H!tF%ki2l2H!tF%li2m2H!t@%mi2n2H!t@%ni2o2H!ur%oi2p2r!sn%pi2q1q!s1$qi2r2H!$;a$ri2s2H!#35$si2t2H!tQ%t!tc'u1!uR%u!$9c%!#aL&93Q<fQ8@O2S>T!$%b0>T!{r,O2eg02CLS>UQ<fQ<jO2eQ3dp-0g02DQS>V!$'e&kO3g02DnS>W!$+-,g02F2S>X!sL-S>YO4Q!sv%>YO2n010!s#$20101eQ<leQ:mQ<oQ<{!$+,+<}!tn+<|Q1d!$'R&!$&l$!$&?$!$%a$=9Q=;Q=<Q!$$,2!#}@?<5Q<7Q<8Q!%?hU<;Q!%>wF!%>O4!'qc1c!#MF'!#}`+S>Z!#75S!#Id2L!&A#%zO2S>[!sE&>[!#I9+S>\O!-_|N47!#I>1!sI5!#HP1!'Ev,f<Q5A!#I+>!sj+5CO4f4Q5?!-^|9!sx-!s=%;u!-^bT!&}N\!'#&+6a!-Z#bE!&}K/!#CkZI!-Yl^4U!#u,^;y!#u,^5H!#u,H!&F7D!-X,e!-WPD!-Vsq!-AE+!#s{0!#DQ~!#DQ7!#t%f9o!%`b$Q!-;R%>]!#C9&XQ12f;f<O3Q>RQ!'DQ$A!#CB$5X!#s6&>9fEO2Q>9!#s%:Q1bf=!#t~%>O2S>^O2S>_!#u+%!#CBm!#CHr!#s2>6!#s2-4!%|u$>`!%?P'>HO2S>a!#s-+f!#s-&<?!s8,p+01e!sW$!sl%!$y{I6Q1M!%5v+bp+01jp!%?X%20!#rUY!-Ug~!-Ug~!-Ug1!s+$L!#?K~!#?K~!#?K-!#?,,!}zE>\!#>KK;!#>KD!%Um3!%U60!%Uj9<Bf4!sN0!#>>1!sk1!%T~~!%T~~!%T~/5G!#Y=Q!#W8H!%T`3!#<3~!#<3~!#<3:!#`1%jQ5i!#Yj=!#<8~!#<8,!%S_]<IQ!%SK,4!%SK/4Q!%uN<!#M+$K!#M++!#;:~!#;:I!%SH;6O2Q>`Q>aQ<?!#:K,!%u_H!#:N+!#:E71!/FX~!/FX~!/FXi!#U86>O2S>b!$7[&!#U8%b!yB,O2e!#T;%<m!#U3'Q!#U-+nO3Q!#U%/Q!#T|+nO3S>c!#T|+c!#T|5o!#T|$rQ<z!$Z'3!+592!'0F%S!'0F3p+01C!'0I1>!+3s0p!$Z$%9;O2S>eO2S>f!'9N,>g!'-d+S>h!#X@1h!$Z|,!#>'MT!u69Z!u68J!u61!u34K!+6'+>i!u0/j!tf%!vX%>jO2Q34!vf'!v`:\!tP8L!tPBM!tP+!'eL,!&a24!#|T/=F!tS<]!tS8M!tSBN!u}-k!tV2S>l!#cD&!v&$l!$Ys2!tX:_!tX8O!tXBP!v,;!$51/!v2&!#D#4!&vU:!$%h'dO2S>!+Tk0!-Jc+<!+#p2>n!$%h2g!$%h4o!$Z{8gO2S>!%8m00S>q!$Z~YoQ9!zV$r!u-,o!wZ+<6O2S>s!z^+p+021Q<9!vO3S>t!$[9M4!v6,L!#^X+u!&y35=IQ=AfQ!&A&%PfT!$[;$>vQ9X!#o;T!s%-!$ZI77yO2S>w!$[12=!{K$!$Z],9|Q=NO3S>x!$&E&2!$[N%!$&/'S>y!#`$&y!$ZnXA!#G8,A!#H<+!s=-!'^s;A!'_S%AO2!sc-5@!sc1!sA-!t+&3!t7,0!t72!s?+5!s1+:>!sv3!$'??!tk3@!tk'!u\4!sP-!t7%9!u/4!t%<!u`%>!u4:!u:&1!%yB-!t5,;!uF5O4S>z!$\s|!$&:+!#4d$!#~X&{!#GP'=TO8S>|!#H&C!tQ\!'|%4!$^L'!$[?'!/wz%>}Q!'{y/5M!s6$S>~O3S?0!'{O-!#LY_!$^o%r!sr3>{O8S?1!#esD!$]#D!$\'D=!/n|`!'eN$!vu&MQ4!v9,S?2!t$`>}!#h'O5!'`1C!$]n<!'&<G!t-[!-?-<EO6!tF-!$Yt4O8S?3O!'#W~!'#W;i2v5__x1!/qN$vi2w!s5$!/qO$w!s+$!#P@Z!s%5:bQ!$Z$&S?!#DR'!#AH%f7Q1cf@!&~+,<!#BG&?5!&rr,2Q34Q:!$&{&?6!#@o&GQ2HQ:c!#A+/5XQ:d!s2&!$Zn&AO!'$k/@fAO2!s9+EfB!']1+SQ1TfEO2S?7!'$Z$RQ:QfK!s0+MO2Q:Q!s%-SQ:!+@='bfA!$[2~!s+$S?8!s;2!$'Wr!'$/-v!s+$w!s+$!-Wk4p+02<!#g@$?9!$'f+!$DQ&!+/5$?:!#gJ+n!#gJ%S?;!#G?:2=!#G?7m!#N$1?<!#GB3n!#Ht+?=!#Ht2?>Q?<Q;o!tW-!#D7$=Q;oO2S??!sl,p!&$e%1mp!$,N&<!$]%M?>Q9>O2fOfRfUf1fXfYp!#i<&fp!#Uz%22p+023p!']F_i2x!$\p$9!#3@$xi2y!$]%%!#Tp$!'Dg$b!#T^,!$]%~!$]%~12yi2z!ud&!$,U$z!s+$x!s+$!#j:0!'%[$=!#4^$SQ!#U09f0!yE+@!y\,E!#T^&?AO2S?B!#M~6!$6V-!+bX<=!t-'Q>eO2S?C!#SG,?D!tj/f0!s}8S?EQ=`Q?D!$ZQ%!$_A1!$ZA'xp+01TQ8q!#P?+!u3%F!t@/G!sX$!$_Y&?G!$Ti&1x!s3,!$_Y-!s;&!$_Y9!tK1U!#O>+EO!#Qn6F!}R-H!td/I!#XL$?J!#Md$?J!#R#/Q=gQ!sI&Q!$_z8!tV1VQ;`!tL6G!tL-K!tL/L!tL&!%+<%?M!$ZV/Q=lQ!sI&!$`A6!tI1WQ;c!tI6H!tI-N!tI/O!#V4%!$Zx'Q=oQ!s<'!$``5!t<1XQ=:!t<6I!z{+PO2S?Q!t?/R!t%%?R!$a/-!s<'!t9>YQ==!t96J!uO-S!|3-!su'=tQ=vQ=wQ=zQ={Q=~Q>0Q>2Q>3Q>5Q!$\V$>7!s+$8Q>:Q!$[0$!$Z[$!$Y}$>CQ>DQ>EQ!$Xk[!#X=B23O2S?TQ2EQ>u!#<M&U!$X_2!0]W4?V!$Xb86O2!#Ww1?W!$XbdQ1!#BKK!&p%2_!$Xk;<@Q!$XJ&!$XL3S?X!#U8L>!#Q;,!s2/!/o52>!#R5+>!#Rf1>!t-7!s]&4Q:>!t$2!sU'45!sp4!$Y$?!tx;>!tx;@!sM/S?Y!#Tc=!tb+0!tb1!s?+;u!s1+:9!s~1Z!#TT'?[!#TTB!#N5D!s=:!$YiD>KQ5PO7O8S?\!#L|Y>M!+42$?]!tt[!$WmI!#UF>F!#U6&!#U$$^Q9FO3Q4EQ!$X'd:FQ!$WVF!#SZB!#|?-!#Q-\!#R6/!$T&&S?_!#yJ~!#yJ,!#Pf4!%'kj!/:4+1bf:f;O2O3S?`Q1Vf=!$T=->f=!/eF$!#7`&aQ=^Q!$T$0!&Nj$1cf?!#:_+f>!#;j%bO2S?c!#:Z,1!$TI&4O2fAO2S?d!$TL-DQ1Vf?!/9S$!tO%<O2Q=_Q1VQ>_!#{N$63!s%&>]Q>]!#Ch$f=!$T7bS?e!sG>!#Ogx!$8&>?!$T3-O!v+%V!#>9%SfO!$T3$!$v'+20O2fO!#>w$21!#Mw$op!$T=QWfMfSfNf\p!#|P&3p+026!#|UYOS?!#Jv$!$TB~!$TB\!#Nx$!#LQ$!&Fc0B212!/Ne$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!0i>$!$Sq$r!s+$s!s+$t!st-uQ1xQ?D!#LT%{!s1%!$8u_!#stC`O2S?gQ2EQ9!/pf%S?h!#sY2c!#B]4!1%W0!%P</!sF$j!#sLY!&j^$S?kQ9WQ8x!#s7-1mQ9MO!#s72?l!#s7M0O2!$w621!sx,S?m!#sA5!'mN+S!sb&!#v2+S?nQ:PQ:!#Z&+7!#Z&%o!%6`+!t8'7!#Hx$p!#Z&+i!#Z&'!$FY$v!s;+7O2S?rQ=K!sP,p+01gp!&=%%!%6d$7!'\/Pi!#Yh'8Q=KO2S?s!+7E3ap+0!%,G$e!~C'1mp+01np!+7E~!+7E~!+7E~!+7E/>dfwO6!$0>8SO2S?t!$,60?t!$^P/!$0>&p!$0>6q!$0>=qO3S?u!$0>'?u!$0>5r!$0>$uQ<y!$0>5>f!$/,,?v!tu2v!$/,LT!#Qt/!$&E$X!#b+7H!$&E8!#S<$w!$-Z-?w!$-Z1>i!$,U6!#5_-!$,U/!tY-[!tY8K!$'xAL!$'x+!#cO$x!#<V&!tm$x!$,E4>k!$+@;!#S5/!#7VK>mQ>nQ>oQ!$&}U>rQ!$&4F!$%n73QQ=AQ=JQ2PQ!$%cj!'|/'>wQ:5O!+d^6!0CC+!%]=&=MO3Q=N!#S3,O2S?!$%R&?!$%R8!#|aD!#{X~?0!#K#2!#yj/!#t%~!#t%>!s+$v!s+$!#sor!#sc'?5O2Q!#s&'!#p=~!#p=O?9Q?:Q!#o_$?!,L0$S?z!#nT3!#nGnz!~b$fQfT!#nG~!#<H&!#kP$f!#:P,!#n1~!#n1~!#n1'!s+$!#m~T?B!#mBC?CQ!#lL%C!#fq%!#lL&?F!#Q>'!x3$F!#7o%!t#$!s3'!#ko/!s;%!#ko2?H!#<@%{!#EN$?{!#8`/Q=g!sI'!#jy2?K!s`&|!#9^$?|!#j54!sI%!#j5/?N!#:8%!#iI0N!sP21xQ?Q!s:%?Q!#hZ/!s<&!sJ&S!s4+!#gq~!#gqb?TQ?UQ?VQ!#fh~!#fh5!#ey,!#alf!#a%D!#`b~]!uH$^!#`3:!#]j~!#]j~!#]j/?`Q!#]71?cQ!#\N,!#[$~!#[$LQ!#Xc~!#Xc~!#Xc~?C!#Xc+C!#Xcz?gQ?hQ?iQ!#WdU?kQ!#W0F!#V`@?nQ:aQ:gf0Q?oQ?pQ?q!#UYu!#UL$!#UJ2!#UEp!+2b~!+2b~!+2bN!#UE>UO2S?}!#SN1}!#UE7s!#UE6t!#UE=tO3S?~!#UE+~!#UE5u!#UE$xQ!&VK$!tm%>g!tZ+>f!%@X$3!%4[b!|Z~!|Zc!#o`Z!#Q^3:]!$S|3M!'n]'!,7T<{O!,7T39}!#Q|5@0!t?&@0!$TPP!#{?%!,7?'6!0nM1!,7</:@O!%VA65Q:?O!%5JB?Q9^!,5h7!,7r%!,5IA!,5}1f?Q!,7A$O!%WPZ!,5>D=!$rd,!0jdG!&+j[!$LF,=X!0iog!&+:'!sraM!,XQ/!$O_-@1!t$aG!,710@!#FYC!+TfD!,5I[6_!%V@G!,3@D!$PNE!+Sd~!+Sdz:OO8!s$C!#\r~!#\r=!$$;m2Q4vQ5\Q!0fv1:RQ5XQ!,-X1=!,-X,?Q1bf6f@!$PY,6fA!$PY'4vfFO2Q1RQ?7fH!s0%:c!,-G'cfL!${}$:U!s%&!%9V$CO2S@3Q@3!#>U+!$%=$AQ:eO2Q!,,~$!$Rx+!#K<=!s+q!#_^~!$$:8!#FE'!#t{1Q?s!#FK7!#FHP!$P|$8!#lC7h!$P|1@4!#uB3]p!#uG4!#F{-!#FtST!|F$!#Ft~!#Ft~!#FtC!#DW~!#DW~!#DWH!#3sM!$C&1>xQ;qO!%t/S!$?_+:8!$?M,5Df>Q!$@88!s+$46!$A=;5!#BE/1!tBA!,RB6>Q!$@Y$!$D%;!s63:!$D93!#C]F!#BKD!#@1D!#?\D!+l<D!1%_D!1$}D!+k\D!#>T~!#>TY!$BxE9lQ3a!%:VEO!#aJ~!#aJB!}oS=]!#=|%<Q1bf3f=!#>7,3!&Cy$Vf>f!+La%5Z!0?S$]!%;3%6Q>^!%kt'!%Om4!#=|&<Q1cf=!$$_'bO2!#Sr+!#=c~!#=cg!'I~+!#=Q$=K!#=A,!#\a[!#<k$P!#<e,!#\X6!#<[P!#bP$!#\Q~!#\Q~!#\QD!#\F7QO2S@!$pe0!z9%@5!y{,!#\K,v!#\K6w!#\K=wO3S@6!#\K'@6!#\K5xe!&~p/g02L2!st/3iQ11!sw%O2S@7Q<kQ3iQ@7Q<n!s/'q!s/'t!s/'wQ3TQ@7!&sz-S@8O4S@9eQ@9g02M;p,2fxQ1Og02NGS@:Q88Q3iQ3dQ7Y!s/33eQ3TQ3d!sw'S@;!th$?Q;5O1g02OYS@<!-O8'1S@=!sF-Q@<Q8JO1!s90=!s4><Q8XO!&v6$!s9%!u?1>Q;8Q<bQ@8p!&wC+Q!&wx-U!s1,DQ!&x66!&x',!&xA%!$if,!&wx>C!&wx>S@?Q7n!&wy$Q7!0#|$=!s/$!2Wq$=Q7J!2[+$@@p+01WQ7Lg02P^Q8<Q7MO1S@AQ3iQ;5Q7v!-lX$!s4,!+l4%!s9/{!s40|!s40}!s4+8O!s/'R!sF,3s!sT/3t!s4+;3!sT'X!s/'Q!sO,59!s},!-mq%!sB+7w!s40x!s40y!s40!uP07!u=07!u=07}!s40~!tL,N!t~'2!s8';!sO,83!s]/84!s405!s406!s407!s408!s40!uq$T!zN%3!s$aS@BQ3Tg02QgS@CO1Q1yQ8W!t<%!',#16mO!',#61[Q6kO1!sB+!'+s71[Q16Q6l!}I%D!sS,!'+o&!'+^'<`!se31zQ!sX-!s=,!-t0%!sB8{!s=9|!s=9}!s=83q!s=9r!s=9s!s=9t!s=9u!s=857!s=98!s=99!s=9:!s=87w!s=9x!s=9y!s=9!wR97!w697!w697!w697~!s=880!s=9!xh982!s=93!s=94!s=95!s=96!s=9!w{98!w{98!w{&!'4j2!s$c!t6$gQ<j!s/'m!s/'p!s/'s!s/'vQ3TQ<g!#3D-Q3T!#=u%<gO2!#3f$<g!~f%11!s%&;5Q12O2S@EQ13O2S@FQ;5O2S@GQ;7Q!s4$!s/$EQ13Q;7!sV%!'/p,O4!+~A,8X!v;%!scBUQ8B!s^1!/##&!scFS!sc_>Q1sO4!-f$$8J!sYH@!t>>TQ@G!#7V/9S@HQ:!1x;$1g02RmS@IQ10!+~H$2S@J!t1$!s9+Q!sU$O4S@!0wg%@Jg02T6Q1OQ!#Ak%eQ@;Q@>g02U7Q7J!#@+$g02VCQ12Q@?O2Q@8O5Q!,#U&8Q@KO3dQ3fg02VcS@LQ14!-ef$4!2j>$!+vi$4f2O1f1f0!#Mn&g02WAS@M!-<6$Q!s/$1O2O3S@N!#L:$!$0Z%@M!0:\$!s/%0!#NX'4f3O1!sA$!&WX&@OQ@N!sB&4O1!t$$!&^W+Wkf2!tO%f0n20!#F;&12!s-%0i2{2b!$=`${i2|2b!1QC$|i2}1n!s1$}S@PQ!uW4@!#My${!s+$|!s+$}S@Qf0Q1=Q7KQ1aQ7JO1S@R!&Vx%7JO!-mS&@M!sK%O!s1'@RO2O3d!-`[%uf4f3!u+&L!/>--g02XOS@S!'=e%S!'=e;V!s1,EQ!#E%6!#Dv,!#E4%!%'],!#Dk>D!'=eL@Tg02YTQ@HO1S@U!xr%RQ!0AJ&Q7Vf0g02ZXg02[`Q;8g02\hO2Q@!&g>$7YO3S@V!vR$!/?5,U!/?54!v9%]kS@!#L5&XQ@!tG$4!/AY4SQ!#F8$X!/AY2!+~P$!u+$^o!u+&XO2O1g02`1S@YQ@T!s_$g02a8!sG&ZO3!/B2%O2!#l'$!/@`$!/C,/!wx+T!wx<W!s1,F!x68U!xA4!%/1,!wx?E!wxN[Q!wn0!wC5V!wC8Q!w>+YQ@[!w>:T!/Eq%Y!w>:[Q!w4%Q@YQ@[!ss&!v}9!/G&@U!t7&Z!/G&8Z!/G&J!wR$!tE$!/G,G!sU%!/G0?W!/j6H!yJ1V!yJ<Y!s1,H!s1,X!yk8G!yJ0I!yJBG!yJN\!yJCX!yJB[Q@\!yJ:V!x9&[!yJ:\!yJ/\!ss&!yJ3!vl0W!vl<Z!s1,I!w&8X!w54!%5O,!vl?H!vlN]Q@Uf1!vl51Y!#;o$!vr&Y!vrB\Q@]!vr:W!vr&\!vr11!vr']!vr/]!ss&!vr1!}6AY!t/&^!}69^!}6OJ!}6QJO3O1S@^!}9=[!}9H!yE+Y!yE<\!s1,K!s1,[!yf8J!yE0L!yE+@^!y+HQ@Uf3!y%86!y%-\!y%B_!uI&Z!uI<]!s1,L!u_8[!uj4!uI&M!{hBK!{hN_!zv:Z!ym&_!ym14!zv'_!zv/_!sP%!zv3!v`57!v`-]!v`B`!v`&[!v`<^!s1,!vv9\!w%4!v`&N!v`BL!v`N`!v`:[!v`&`!v`15!v`'`!v`/`!sP%!v`0!~VA]!t,&b!~V9b!~VON!~VQN!#<f@_f1O2S@a!~VD!y329!#KG$a!y&>c!y&&^!y&<a!s1,!'i%,`!s1,_!s1,O!y&0Q!y&BO!y&Nb!y&:^!w{&c!w{18!y&'b!y&/!,[w$!y&2!v+/d!v+&_!v+<b!s1,Q!vB8`!vM4!v+&R!v+BP!v+Nc!v+:_!v+&d!v+19!v+'c!v+/c!sP%!v+-!|-Aa!t'&f!|-9f!|-OR!|-QR!#;^$d!|1=c!#;^H!xW'f!xW&a!xW<d!s1,!#nh,c!xx8R!xW0T!#;f+d!#;fI!x;8b!w6&g!w61<Q!,R^-b!u7<e!s1,T!uM8c!uX4!u7&U!zhBS!zhNe!z0/e!uE%!z0/!ul4c!ul&h!sH$S@f!uo+=Q1a!#qY%g!sH,O3S@hf0i2~1x!xX$~!sz&!s`3!vQ+c!vQ<f!s1,U!vg8d!vr4!vQ&V!vQ/;\!v=LiQ@A!v=+i!uL%3TQ@C!{P%!vB:d!vB&!0Gd1>Q!v7%!0Gg&!{s%ef0O1Q@hQ@PQ!#Z~'NQ@g!#Zv&M!#Zv2N!#Zv+g!#Zv/!#9P&!#vR$M!#vR,MO2dO3Q@gO3Q99Q1>Q@g!}V$!u13f!u1&k!xM&j!u4+@f0!s?,O3i301bpB0130f1Q7Nf0O6!su5e!su&j!v$1?!#4B%!s=%O3g02b;!#51=g!sm&l!#518l!#51?=m!#4wLX!#4w$kO1S@l!#4z:i!#4zBf@Q:m!{M'!v`-!t}&k!t}/!1'wN@O:S@m!u@,1Yf@Q7OO2!u]$i!u]1!sC%S!sC%!ud9W!ud%n!#7]31YfB!#F7,h!ug9S@oO2f0Q:mQ@mQ@og02bU!uEM!z,$f@Q7XQ3fp+01Lf8O?g02cnS@p!u9+1`Q7UeS@qO2S@r!#30/f!#30;i!s1,!#S],h!s1,g!s1,W!#30/Y!#8l+n!#3'Gg02dLS@sQ@BQ@q!#;~$!#<@&!%750h!$Ip7X!%75AY!%75'O1S@tf<Q@qO1!~{$>Q@tO2O6!w|&@rQ@tO3Q!v[+A!,hM%7R!3[0+7R!~i%!vr$uO2S@v!vr0g!vr<j!s1,Y!w08h!w;4!u9&Z!vr,k!#<`I!vm%!'Gm$1Q@lf=Q@u!um,l!um/vQ!}b$!,mC,fB!,lz$@w!|$$!1#;4B!|$$S@x!|'=!0RK%S@yO3S@z!|-3D!|--!0RZ5S@{O2!#6i%!x{8j!x{8Z!$Om2|!x~4[!%k8&@}!z%%>!tc%!#]L$=rO1S@~O3!#7A$!%s-&x!tA%<<O2SA!$?i$X!ti,!%t<-\!z,-Q!so'2`g02eP!s^$!s[%!uI1A!%t#'@}O2Q=!2kC'>!v2%Q!'vy$!s:%b!u?-A0O2SA!'GF/YQA1O3SA2eQA!'}x0\O!sO0[!s=-3SA3eQA3!'Gl<mO3SA4!sf/]QA4O3SA5eQA5!%P1+]!'Ea$9!%-:&!%P'1`!'EC9>s!xm-0!%Q^a27!'zH028O!%O03!&D;3!%m\2:!'G=H:O!%mY1!%R%X2BQ9!2c8$!u%&B!s3'Q>G!s1+!%NN$DQ>H!u44!%R5L!+&I42!su-!$SC>!si+=!si5!%F:-!$HwL!-O3~!-O3~!-O3~!-O3y9nO!$O>:!&w~~!&w~3!y3N!-O$E9s!#9/,!s+S!&vVs!%Zw'N!'jI-O!|4,!2BT%!s5'?O2SA6!sJ$!s\%!&b]I>!#8R$2@!%ZB'OQA6O2!$N6+2Dp+02E!$M}R!$L,$!$M}~!$M}~!$M}D8Q@|p+01OO6Q@wf1O6Q:mQ@zQ@{!#O?&y!#>Q1!#@m8Z!#cY&p!#>g$!#B7%yO2Q@x!#O3$UQ7Zf<f1g02emf1Q7X!#Hz$f0O5O2i312Hr!sd$!$-Q$pO4O4i323A10pB2132i333A1!}H$33!$N<$i343Hms!s9$!#Ql%i354__rc!s:$5!sw$4i364Hinv!s4$6f1f0O2n211100001012!s/$!#:w%ui373Hf!tZ%7!sSE82H!~T$38!sRC!s+$_!sL'0!sL-12~000i391e!u-$9i3:4Hsok!s4$:i3;3Hf!x5$3;i3<3Hv!s3%<i3=5Hpin!uy%=i3>4Hsc!vO%>i3?3Hs!v$%?i3@3ShD!tx$@i3A3ShL!s3$A!t_+0!uY;B3ShW!sS$B!sSEC3ShP!sS$C!ua7!sS1D3ShI!sS$D!sSEE3ShS!sS$E!sSEF3ShZ!sS$F!sS=i3G1!{~$3Gi3H3K!z:%3Hi3I2K!yS%I!uhEJ3K2!s3$3J!tfEK3K24!sS$K!sSEL3K2!tU%L!sSEM3K26!sS$M!sSEN3K27!sS$N!sSEO3K19!sS$O!sSEP3K!2cZ$3P!sSEQ2K!t#%Q!sRER2K!s~%R!x??S3HK'!xA$Si3T5Hmas!|T%Ti3U4Hh63!s4$Ui3V5Hcbr!sR%Vi3W5RDval!s5$Wi3X7Hdidx'!|Z%Xi3Y3Hpo!s3$Yi3Z3Hhm!s3$Zi3[4H!s_'[i3\3H!3^v$3\i3]6E!3^s'3]i3^5!s5,^i3_2!sQ&_i3`4!3_g&3`i3a4Hta!~C%ai3b6!t[%!uu$bi3c5Hop!&Qv$3ci3d5Hhold!s5$di3e5Hbits!s5$ei3f3H!#@J$3fi3g3H2!vd%gi3h3H!/0G$3hi3i3H!2hi$3ii3j5!t?$!s5$ji3k2HM!s2$ki3l2HK!s2$li3m4reg!t7%mi3n4!tE+ni3o4!tb+oi3p4!sv+pi3q2o!#`|$qi3r1m!s1$ri3s2SV!s2$so").
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
