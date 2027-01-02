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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import If6_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_If6_3 () := KReplay.lz_vm "##yfI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t_G1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6U5If6_16KREGS6C9!spU3J6S:InffastCtx6ffx_of!tbW8ZlibSpec6zmodel<InflateState:is_lenbits!t&t;is_dist!t'$!uyZ8ISLayout<codeptr_addr!wa`3IS6:is6_LENFIX!srd;is6_DIST!ssZ!wfGcode!wf|code!}425Logic2eq00C8!tEVPropExec4getrK!#3kC1!#3k=Z!#3F-!tk-4True01C!t'@4BvWf!z:W2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2le!uO@1!s`>t!sB<3add!xzg;!xz&Fast6x_last!s}s5x_en!t{t7x_wnext!vz@3!v^<4lxor!y&e5zaluwK!#9l?5Instr5aluop!#;$3!|r'x00I!|rV6CatSim6msteps00!#4v\D6U6Segs6u8s6u_segs!~Samk!yaY!t]37s6u_romC;!#7I]5If6_33FXG6dd1_pc!#?O;4bool00!y1Z9!y1%Tac6reg_inK!t6<list!#5+3!sF31K!tvA2!{G<8eqb_spec!{i>and!u~<7reflect!#50=3eqbC!tn<negb!u4,5Lists7ListDef6Forall02I!w,Y6!w,%8sidecond!wv\!so+c_denot!xed3mkE!v2<3app!yoeNoVals!snd2F!{Ke3F0'K!x1j1!#6DF;branch_!sX$2K!#7fc4expr06!sok!~,=3nat!sEC1!tUk1!#@{eed!}sC1!}&a9scs!}'j=!t`%_of_revK!#C';1!#<k7!#Dr$!{se7pins_ok!#9Q<prod00I!xTj0K!t7A1C4!#7_%9micromega9SatDivModCZ_mod_nonneg!s,&!#88;6modulo!sF<>pow_pos!snC3pow!sC<:pow!sg'!#LTr7is_bits!y282eq!y14!vk,:comparison!#;R=7!sL%eI!w:5:ZM!s1';!s\%!uH$!#Wq-!#>:70K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKi!#?+=4uni!t\?4ki!#8I$!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Cl=!v>$!uvG3!sj<!#^Y&2!wk<8B!sl&C!z\@CZ!sT$Checker_sound!#EVA1!sxA=!sx0C!zp<4find!w5I5!#:zevv!#8;c8vb_goalsI!#=i?!#9Ld8f!t7&!sperg!u%&!#=N_6region!uQf;symex!y~%!#e>ffastC6!#=^dNoReads!#FW`9sym_state01!w7bsentry!#>w[!t_5!#MDa3run!xke!uK$!t_%!#MG;6length!#lb=N00!#a3@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~Pe7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#L+_!v2+_logC!#Em68eq_ind_r!#F39x!#tLg<!#tL$_frame!y?d:!#^4$_sub!uJ83not".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition len_step (inp : arr) (fin hold bits val e : Z) : Z * Z * Z * Z :=
  if e =? 0 then (fin, hold, bits, val)
  else if bits <? e then (fin + 1, (hold + arr_get inp fin * 2 ^ bits) / 2 ^ e, bits + 8 - e, (hold + arr_get inp fin * 2 ^ bits) mod 2 ^ e + val)
  else (fin, hold / 2 ^ e, bits - e, hold mod 2 ^ e + val).

(* [comment removed for export] *)
Definition drf_pc (bits : Z) : word := if bits <? 15 then ((waddr! (AddrU.f_inflate_fast + 0x29c)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x2cc)) : word).
(* [comment removed for export] *)
Definition dd_pc (op : Z) : word := if negb (Z.land op 16 =? 0) then ((waddr! (AddrU.f_inflate_fast + 0x35c)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x318)) : word).
(* [comment removed for export] *)
Definition dd1_pc (op : Z) : word := if negb (Z.land op 64 =? 0) then ((waddr! (AddrU.f_inflate_fast + 0x744)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x320)) : word).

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
Lemma blk_LEN : forall SV m ob idx hold bits fin regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < LCN ->
  let here := code_at s (is_lencode s) idx in
  let op := code_op here in let e := op mod 2 ^ 4 in
  getr regs 5 = zw (LC + 4 * idx) -> getr regs 13 = zw op -> getr regs 14 = zw hold -> getr regs 15 = zw bits ->
  getr regs 16 = zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (e <> 0 -> bits < e -> fin + 1 <= IN /\ e <= bits + 8) ->
  let '(fin', hold', bits', len) := len_step (ic_input c) fin hold bits (code_val here) e in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x244)) : word) m s6u_rom) (mkst R (drf_pc bits') m s6u_rom)
   /\ KR R /\ getr R 14 = zw hold' /\ getr R 15 = zw bits' /\ getr R 16 = zw (I0 + fin') /\ getr R 27 = zw len
   /\ (forall r, reg_in r [5; 6; 13; 14; 15; 16; 27]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN /\ 0 <= len < 2 ^ 17.
Proof.
  intros SV m ob idx hold bits fin regs HK HM Hidx here op e H5 H13 H14 H15 H16 Hbits Hhold Hfin Hpull. subst e.
  pose proof (lencode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (ctab_read_val s6u_segs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval. change (code_op here) with op in Hop.
  pose proof (MEMI_in C SV m ob HM) as Hin_m. pose proof Hinp_b as Hinb.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  set (e := op mod 2 ^ 4) in *.
  assert (He : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  assert (He15 : Z.land op 15 = e) by (subst e; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof HK as HK'. kr_destr HK. clear_layout. clear Htab HM. unfold len_step, drf_pc.
  destruct (Z.eqb_spec e 0) as [He0|He0].
  - destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
    + symex s6u_segs fastC6 30%nat [true; false] [RVal (EVar 39%nat)]
        [(5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
         (16, EAdd (EVar 37%nat) (EVar 38%nat)); (8, ELit (-1)); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536)] NoRegions
        [LC; idx; op; hold; bits; I0; fin; code_val here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x244)) : word) m s6u_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [rewrite ?He15; subst e; lia | guards] end.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LEN0a" G end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (27%bv : reg) as A27.
      split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite (Hfr 15%bv eq_refl); exact H15|].
      split; [rewrite (Hfr 16%bv eq_refl); exact H16|]. split; [exact A27|]. split; [fr_weak Hfr|]. lia.
    + symex s6u_segs fastC6 30%nat [true; true] [RVal (EVar 39%nat)]
        [(5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
         (16, EAdd (EVar 37%nat) (EVar 38%nat)); (8, ELit (-1)); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536)] NoRegions
        [LC; idx; op; hold; bits; I0; fin; code_val here] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x244)) : word) m s6u_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [rewrite ?He15; subst e; lia | guards] end.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LEN0b" G end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (27%bv : reg) as A27.
      split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite (Hfr 15%bv eq_refl); exact H15|].
      split; [rewrite (Hfr 16%bv eq_refl); exact H16|]. split; [exact A27|]. split; [fr_weak Hfr|]. lia.
  - destruct (Z.ltb_spec bits e) as [Hbe|Hbe].
    + destruct (Hpull He0 Hbe) as [Hin1 Hbe8].
      destruct (Hinb fin ltac:(lia)) as [Hv0 Hv1].
      pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
      assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits).
      { apply zalu_sll_small; [lia|lia|]. apply byte_shl_lt64; lia. }
      pose proof (pull1_lt hold bits (arr_get (ic_input c) fin) Hhold ltac:(lia) ltac:(lia)) as Hh1.
      pose proof (Z.pow_le_mono_r 2 (bits + 8) 63 ltac:(lia) ltac:(lia)) as Hh1'. change (2 ^ 63) with 9223372036854775808 in Hh1'.
      assert (Hh1n : 0 <= hold + arr_get (ic_input c) fin * 2 ^ bits) by nia.
      assert (NM : Z.land (arr_get (ic_input c) fin * 2 ^ bits + hold) (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = (hold + arr_get (ic_input c) fin * 2 ^ bits) mod 2 ^ e).
      { rewrite Z.land_comm, (Z.add_comm (_ * _) hold). apply negmask_land; lia. }
      pose proof (Z.mod_pos_bound (hold + arr_get (ic_input c) fin * 2 ^ bits) (2 ^ e) Hpe0) as Hme.
      assert (ZS : zalu ALU_SRL (arr_get (ic_input c) fin * 2 ^ bits + hold) e = (hold + arr_get (ic_input c) fin * 2 ^ bits) / 2 ^ e)
        by (rewrite (Z.add_comm (_ * _) hold); apply zalu_srl_small; lia).
      (* [comment removed for export] *)
      replace (bits + 8 - e <? 15) with true by (symmetry; apply Z.ltb_lt; lia).
      symex s6u_segs fastC6 30%nat [false; false; false; true] [RVal (EVar 39%nat); RVal (EVar 40%nat)]
        [(5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
         (16, EAdd (EVar 37%nat) (EVar 38%nat)); (8, ELit (-1)); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536); (40%nat, 256)] NoRegions
        [LC; idx; op; hold; bits; I0; fin; code_val here; arr_get (ic_input c) fin] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x244)) : word) m s6u_rom) R HR Hfr Hms.
      all: try side.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [rewrite ?He15; rewrite ?Z0; rewrite ?NM; rewrite ?ZS; subst e; lia | guards] end.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LEN1" G end.
      exists R. split; [exact Hms|].
      split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15. symex_reg HR (16%bv : reg) as A16. symex_reg HR (27%bv : reg) as A27.
      rewrite ?He15 in *. subst e.
      split; [rewrite A14, Z0, ZS; reflexivity|].
      split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [rewrite A16; f_equal; lia|].
      split; [rewrite A27, Z0, NM; f_equal; lia|].
      split; [fr_weak Hfr|].
      split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]. lia.
    + pose proof (Z.mod_pos_bound hold (2 ^ e) Hpe0) as Hme.
      assert (NM : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = hold mod 2 ^ e).
      { rewrite Z.land_comm. apply negmask_land; lia. }
      assert (ZS : zalu ALU_SRL hold e = hold / 2 ^ e) by (apply zalu_srl_small; lia).
      destruct (Z.ltb_spec (bits - e) 15) as [Hb15|Hb15].
      * symex s6u_segs fastC6 30%nat [false; true; true] [RVal (EVar 39%nat)]
          [(5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
           (16, EAdd (EVar 37%nat) (EVar 38%nat)); (8, ELit (-1)); (18, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536)] NoRegions
          [LC; idx; op; hold; bits; I0; fin; code_val here] NoVals F0 F0'
          (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x244)) : word) m s6u_rom) R HR Hfr Hms.
        all: try side.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [rewrite ?He15; rewrite ?NM; rewrite ?ZS; subst e; brc | guards] end.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LEN2a" G end.
        exists R. split; [exact Hms|].
        split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
        symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15. symex_reg HR (27%bv : reg) as A27.
        rewrite ?He15 in *. subst e.
        split; [rewrite A14, ZS; reflexivity|].
        split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
        split; [rewrite (Hfr 16%bv eq_refl); exact H16|].
        split; [rewrite A27, NM; f_equal; lia|].
        split; [fr_weak Hfr|].
        split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]. lia.
      * symex s6u_segs fastC6 30%nat [false; true; false] [RVal (EVar 39%nat)]
          [(5, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
           (16, EAdd (EVar 37%nat) (EVar 38%nat)); (8, ELit (-1)); (18, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536)] NoRegions
          [LC; idx; op; hold; bits; I0; fin; code_val here] NoVals F0 F0'
          (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x244)) : word) m s6u_rom) R HR Hfr Hms.
        all: try side.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => first [rewrite ?He15; rewrite ?NM; rewrite ?ZS; subst e; brc | guards] end.
        all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_LEN2b" G end.
        exists R. split; [exact Hms|].
        split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
        symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15. symex_reg HR (27%bv : reg) as A27.
        rewrite ?He15 in *. subst e.
        split; [rewrite A14, ZS; reflexivity|].
        split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
        split; [rewrite (Hfr 16%bv eq_refl); exact H16|].
        split; [rewrite A27, NM; f_equal; lia|].
        split; [fr_weak Hfr|].
        split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DRF : forall SV m ob fin hold bits regs,
  KR regs -> MEMI SV m ob ->
  getr regs 16 = zw (I0 + fin) -> getr regs 14 = zw hold -> getr regs 15 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := refill2 (ic_input c) fin hold bits in
  exists R, msteps s6u_segs (mkst regs (drf_pc bits) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x2cc)) : word) m s6u_rom)
    /\ KR R /\ getr R 16 = zw (I0 + fin') /\ getr R 14 = zw hold' /\ getr R 15 = zw bits'
    /\ (forall r, reg_in r [5; 6; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H16 H14 H15 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'. kr_destr HK.
  pose proof Hinp_b as Hinb. unfold refill2, drf_pc. clear_layout. clear HM.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    symex s6u_segs fastC6 20%nat [false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(16, EAdd (EVar 32%nat) (EVar 33%nat)); (14, EVar 34%nat); (15, EVar 35%nat); (18, ELit 2); (8, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (37%nat, 256); (38%nat, 256)] NoRegions
      [I0; fin; hold; bits; x_lmask X; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x29c)) : word) m s6u_rom) R HR Hfr Hms.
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
  - exists regs. split; [apply mst_refl|].
    split; [exact HK'|]. split; [exact H16|]. split; [exact H14|]. split; [exact H15|].
    split; [intros r0 _; reflexivity|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DLK : forall SV m ob hold bits regs,
  KR regs -> MEMI SV m ob -> In (48, 8%nat, x_dmask X) SV ->
  getr regs 14 = zw hold -> getr regs 15 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  let idx := Z.land hold (x_dmask X) in
  let here := code_at s (is_distcode s) idx in
  idx < DCN -> code_bits here <= bits ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x2cc)) : word) m s6u_rom) (mkst R (dd_pc (code_op here)) m s6u_rom)
   /\ KR R /\ getr R 13 = zw (DC + 4 * idx) /\ getr R 5 = zw (code_op here)
   /\ getr R 14 = zw (hold / 2 ^ code_bits here) /\ getr R 15 = zw (bits - code_bits here)
   /\ (forall r, reg_in r [5; 6; 7; 13; 14; 15]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here) /\ 0 <= bits - code_bits here < 64.
Proof.
  intros SV m ob hold bits regs HK HM Hslot H14 H15 Hbits Hhold idx here Hidx Hcb.
  pose proof (distcode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (fcells_get s6u_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) Hslot) as Hc48. unfold cell in Hc48.
  assert (Hidx0 : 0 <= idx) by (subst idx; rewrite Hdmask_eq; apply land_ones_range; lia).
  pose proof (ctab_read_bits s6u_segs m DC DCN (code_at s (is_distcode s)) idx (idx * 2 ^ 2 + DC + 1) Htab ltac:(lia) ltac:(lia)) as RDbits.
  pose proof (ctab_read_op s6u_segs m DC DCN (code_at s (is_distcode s)) idx (idx * 2 ^ 2 + DC) Htab ltac:(lia) ltac:(lia)) as RDop.
  pose proof (code_op_range here) as Hop. pose proof (code_bits_range here) as Hcbr.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here) = hold / 2 ^ code_bits here) by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here < 2 ^ (bits - code_bits here)).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  pose proof (dc_pos_even C) as [HDCp HDCe].
  pose proof HK as HK'. kr_destr HK. pose proof Hmap_sp as Wsp. unfold mapped in Wsp. clear_layout. clear Htab HM. unfold dd_pc.
  destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [Hz|Hz]; cbn [negb].
  - symex s6u_segs fastC6 24%nat [false; false; false; false; false; false] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(31, EVar 32%nat); (14, EVar 33%nat); (15, EVar 34%nat); (2, EVar 38%nat); (25, EXor (EVar 32%nat) (ELit (-1))); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256); (38%nat, 2^63)] NoRegions
      [DC; hold; bits; x_dmask X; code_bits here; code_op here; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x2cc)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_DLKa" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (5%bv : reg) as A5. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A13; f_equal; subst idx; lia|].
    split; [rewrite A5; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex s6u_segs fastC6 24%nat [false; false; false; false; false; true] [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(31, EVar 32%nat); (14, EVar 33%nat); (15, EVar 34%nat); (2, EVar 38%nat); (25, EXor (EVar 32%nat) (ELit (-1))); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^64); (34%nat, 64); (35%nat, 65536); (36%nat, 256); (37%nat, 256); (38%nat, 2^63)] NoRegions
      [DC; hold; bits; x_dmask X; code_bits here; code_op here; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x2cc)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    all: match goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_DLKb" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (5%bv : reg) as A5. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A13; f_equal; subst idx; lia|].
    split; [rewrite A5; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DD1 : forall m op regs,
  KR regs -> getr regs 5 = zw op -> 0 <= op < 256 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x318)) : word) m s6u_rom) (mkst R (dd1_pc op) m s6u_rom)
   /\ KR R /\ (forall r, reg_in r [6]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_3 ()) [] "#&3vp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ%O1pB1000g002]S1:g003;Q!t9$3gS1;!t0$!t$&<O1S1=Q19O2S1>g004LS1?p,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg005Vp,1sp,1cp,1rO3S1@g006`S1Ap,1sO1g008<S1B!s4+9YS1Cg00:gS1Dg00<3S1Ep,1Sg00=@!sM%O4S1FQ1CQ1DQ!sC+>\!sC,Gf0O<S1Hg00@9S1IQ!ut$@SS1Jf1g00AUS1KQ1=g00B8S1LQ!uU%Mg00BVS1Ng00C2S1OQ1=Q1MO2dO3O2g00CUS1Pf2O1O3g00DZS1Qg00E5S1Rg00EQS1Sf!sP%EoS1Tf3Q1L!wp'7!vf%UO1S1VO2O2f2Q!v_BQ1@Q!vG'Q!vB'Q1FQ1Gf3O<Q1QQ!uR$Q1Jf4Q!uH$!t?'!w|&WQ1NO3S1XO2Q1P!t;$O1O3!s`?!v$$YO1!s`&Z!s`'ZP!s`@;!s`$!s]+[!s]&1S!t>C2!sb$!t~&\O1S1]!sl+^!sl$g00FKS1_!v<$g00FhQ1@O1O2O1S1`!tbAY!tb-a!st$Q!so$P0g00H?!so-b!tuG!tx,c!|O%!t%&d!tw'IU!sy%1S1e!swA;Q1cO1S1f!sm-g!tp&FO1S1h!uPAfO1S1iO1S1j!sd&k!sd&GO1S1l!sd>5O1S1m!s\&n!u1'JmS1o!uV+p!u4D4O1S1q!u4-r!tN&WO1S1s!u4AqO1S1t!sa+u!sa&!sC%i!tQ%vO1S1w!snA5!tN-x!sk&jO1S1y!u6A!y-/z!ux'KKS1{g00Kig00M1Q!v,&!}:+O3!s9'!yI%|!t2A]!t2-}!tj&{!}u$!sk/~!uWA!sk-20!sk,G!sk02!ti$!wq=\!zk/22!w3,!x[%23O3O2!s$=g00M]S24Q1>!s%$Qg00N7S25g00O;S26g00PHS27p,2fxf6!tN$8!|H-!|N/!s5/!s;+t!tV%8!tv%!s$'S29!s3/:!u6&;f8g00QJS2<O5Q!tD'0g00RVS2=f7O1f8Q2<O5!vy&HQ10Q1=O1S2>Q1Ig00SdS2?g00TDS2@!sa$ULS2AQ2>!vZ-\!vP&g00UlS2BQ2>O1O3S2C!v1$VLS2DO3S2E!wA,2f1O2S2FQ1Jf8f1O2O3!#<Q$i201rpB1120O2O2i211RpB0121O2f!x&-6Q!#7R?7Q!#77?7Q!#6w>7Q!#6O$`!s>5aO2Q!#5X37Q!#5-$e!s>5gO2Q!#4O37Q!#41$l!s>5nO2Q!#3Y37Q!#39$s!s>5!~n$w!s>5!~A$y!s>5!}y$|!s>5!},$!|p37Q!|X$!|C17Q!{~$!{qC!so08!wTA8!wT@8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT:8!wT78!wTGQ!#4@,Q25Q26!~k+:Q2;f<Q!#3#0Q2=f;O1!s>&!tU&HQ2>Q!}y+!}p%<!}p/!}k,!}f+0!tw,:!xqA;!xq@;!xq:;!xq:;!xq:;!xq:;!xq:;!xq:;!xq:;!xq:;!xq:;!xq:;!xq:;!xq7;!xqH!sm/<!w3@<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w3:<!w37<!w3E!||>>Q2;f@!||6?O1!s>&!tS&!||7@!||M>!xP@?!xP:?!xP:?!xP:?!xP:?!xP:?!xP:?!xP:?!xP:?!xP:?!xP:?!xP:?!xP7?!xPF!sk/@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk:@!vk7@!vkC!|;>BQ2;fD!|;6CO1!s>&!tQ&!|;7D!|;MB!x0:C!x0:C!x0:C!x0:C!x0:C!x0:C!x0:C!x0:C!x0:C!x0:C!x0:C!x07C!x0D!si/D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ:D!vQ7D!vQA!{Y>FQ2;fH!{Y6GO1!s>&!tO&!{Y7H!{YMF!wn:G!wn:G!wn:G!wn:G!wn:G!wn:G!wn:G!wn:G!wn:G!wn:G!wn7G!wnB!sg/H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v7:H!v77H!v7?!z}>JQ2;fL!z}6KO1!s>&!tM&!z}7L!z}MJ!wT:K!wT:K!wT:K!wT:K!wT:K!wT:K!wT:K!wT:K!wT:K!wT7K!wT@!se/L!uu:L!uu:L!uu:L!uu:L!uu:L!uu:L!uu:L!uu:L!uu7L!uu=!zI>NQ2;fP!zI6OO1!s>&!tK&!zI7P!zIMN!w::O!w::O!w::O!w::O!w::O!w::O!w::O!w::O!w:7O!w:>!sc/P!u[:P!u[:P!u[:P!u[:P!u[:P!u[:P!u[:P!u[7P!u[;!ym>RQ2;fT!ym6SO1!s>&O!ym=T!ymMR!vx:S!vx:S!vx:S!vx:S!vx:S!vx:S!vx:S!vx7S!vx<!sa/T!uA:T!uA:T!uA:T!uA:T!uA:T!uA:T!uA7T!uA9!y9>VQ2;fX!y96WO1!s>&!y9>X!y9MV!v^:W!v^:W!v^:W!v^:W!v^:W!v^:W!v^7W!v^:!s_/X!u#:X!u#:X!u#:X!u#:X!u#:X!u#7X!u#7!x]>ZQ2;f\!x]6[O1!s>&!x]>\!x]MZ!vD:[!vD:[!vD:[!vD:[!vD:[!vD7[!vD8!s]/\!te:\!te:\!te:\!te:\!te7\!te5!x%>^Q2;f`!x%6_O1!s>&!x%>`!x%M^!v&:_!v&:_!v&:_!v&:_!v&7_!v&6!s[/`!tK:`!tK:`!tK:`!tK7`!tK3!wM>bQ2;fd!wM6cO1!s>&!wM>d!wMMb!uh:c!uh:c!uh:c!uh7c!uh4!sY/d!t1:d!t1:d!t17d!t11!vq>fQ2;fh!vq6gO1!s>&!vq>h!vqMf!uN:g!uN:g!uN7g!uN2!sW/h!so:h!so7h!so/!v=>jQ2;fl!v=6kO1!s>&!v=>l!v=Mj!u4:k!u47k!u40!sU/l!sU7l!sU,!ua>nQ2;fp!ua6oO1!s>&!ua>p!uaMn!tr7o!tr,g00Vlg00WNS2GfqQ1LQ17O1S2HO2S2IQ1SO2g00WlS2J!sg$:Q!s<%3g00XOS2K!s6&!sw$KQ2GfrQ2HO2!s:$Q2?Q!s^,Gfs!sA+!v;?uQ2;fw!u{$S2L!v>/?!$@W$XlS2Mf2O1!$0w3;!$0t,;!s;0!$0j2!$0g-N!$0g%O!$1o6;Q!$1<0P!sS&Qn010!s#$20000!u#&!w|>w!w|7S2R!x#-1!vI,t!vI,S2Sg00YJS2Tg00YkS2Ug00[4S2VQ26fvg00\;S2Wftg00]@S2X!sj$AQ1:fuQ2BQ1:!$C8%]]S2Y!s0$^eS2Zg00_iS2[O4S2\O3S2]g00`nS2^Q2Dg00b7S2_g00big00d2S2`g00e;S2aQ!s%~ag00eZS2b!w6%cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33g00f9S34Q2HO1O2S35Q34Q1SO1O4S36Q2BQ2UO1!}G&:g00gBS37Q2\Q35O2Q!s1&!sY&2O3S38eQ!xE&!sA$6O4eg00hGQ2UQ2]O2S39O6g00hhS3:!sN+2AQ2UQ!t@,O3S3;O4S3<eQ3<g00j0S3=!sj$!t'$wQ2WfuQ!y@/v!y@,Q2YO3Q2ZQ!y1$3>O3S3?Q3;f0O4Q!tD%wQ3>Q!t1%@eQ3@g00k?S3A!#3k+v!$9@&M!|?$O2S3BQ1Pfw!zJ&kZS3CftQ1NO4!#6U+!sJ$!v6$Wfv!tn0w!tn<DQ33O2!s?$3CO2S3EeQ3Eeg00l6Q3DfvQ2Ag00m?S3F!wL%m_S3GO2S3Hg00nhS3!}+$3GQ1MQ33O4Q2BQ3H!ve%JO3S3KeS3LQ3KQ3A!tz$RQ1SfxO2S3MQ1TfxQ1VO2S3NO2Q3CQ3AQ3MQ3Ng00oHS3Op,1SQ1mO2S3P!sb%p,1SO2!s2%!s@&!s|&g0109S3R!sZ+O2!#38'000S3!sH$YS3TQ1WQ1vO2S3UQ1T!so$WO2S3V!s}'vO2!s?%g011AS3W!sX,X!s|'S3Y!s/'Z!s^'!sl$[Q3Cg011^S3\!s^%f1O3pB0000i222HapB0122S3]Q!sS$!sd&!t%,pB1!sF$^Q!tz&LQ16O1S3_O2S3`Q!tw+3_!tw'Q!tr%!sH%a!tr,b!s/'c!t:&!tb%3_!tb,!t\'d!t\1a!t\3e!t\&2HO2S3f!tT,!#6m$!tT-!sH%g!tT,h!s/'i!tT02H!tT5j!tT1g!tT3k!v2'jO2S3l!tT,1j!tT2!sH%m!tT,n!s/'o!tT01j!tT5p!tT1m!tT3q!tT'!$Sa%O2S3r!tZ-!s=+!t`1!sT-s!tf,t!s/'u!tf1!sT&!tl5v!tl1s!tl3w!tl'A!t>,x!tl-A!tl9!sT-y!tl,z!s/'{!tl1A!tl;|!tl1y!tl3}Q3Op,2ZP!}u&~!~7'2ZPO2Q!~,'Q3R!sL,!~%240!uX%g012BS41!u/+42!u],!s=,!u]0!sT/3!u]+44!s/'5!u]0!sT'!u]446!u]0!sq,!u]&47f1g013[S48g0145g014[Q!#3+%O2Q3VeS49O1S4:Q44f5Q!s3%;Q3zf8!s3&<Q3tf;!s3&=Q3nf>!s3&>Q3hfA!s3&?Q3bfD!s3&@Q3Yp-0Q1:Q2Bg015<S4AO1g015hS4BQ!s3&6HQ1:f!u|$Cg016fS4DQ1:!sB$7DS4Eg017hS4F!s;'8SS4Gg0192S4HQ4Hg019RS4Ig01:2S4JQ!sQ&Q4GQ!sG$Q!sB%VS4K!sB:;:S4LQ1:g01;eS4MQ1:!#G]%1<Hg01<o!s8$3O2S4NO4g01=RS4OO7S4Pg01>2!s~7f3O6S4QO7g01>VS4RQ4HO1Q4PO8g01?8!sZ,IO2S4Sg01?Zf0f2Q48Q2?g01@LS4TO2S4UQ1I!s9&lf0f2O2Q4TO3dg01AX!t{%f1O3O4S4Vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yd$6i274__p!s4%7!x+&!#;t'0O2f1!#;:&f1!z#06!s+$7f0Q1Tp+01QQ1VO2!s0$p+01MO3i287__arith!tI$8i297__sat79!s7$9i2:!s7&7!s7$:i2;!s7&5!s7$;i2<!s7&3!s7$<i2=!s7&1!s7$=i2>!s7%6!s{%>i2?!s7&6!s7$?i2@!s7&!s{%@!s='A!s=&!tK%Ai2B!s7&8!s7$B!sv'C!t@&0!s7$C!tF'D!s=&2!s7$D!tn'E!s=&4!s7$E!u>'F!s=&!tc%F!s+$:i2G!s=&!tA%G!s+$9i2H!s=%8!tA%HQ3PQ3SQ3UQ3ZQ3]Q3^Q3`Q3cQ3dQ3eQ3fQ3iQ3jQ3kQ3lQ3oQ3pQ3qQ3rQ3uQ3vQ3wQ3xQ3{Q3|Q3}Q3~Q40Q42Q45Q46Q47Q!~i$Q!~b$Q!~[$Q!~T$Q!~M$Q!~F$Q!~?1!~,$Q!~5&Q4CQ!}|&Q4E!|'7Q!}^9Q4QQ!}\9Q!}W$Q4Ng01B7Q!}Z&VO2O4Q!}@%WO7Q!|s+WO8Q4SQ4V!vO$!yC%!wH%5!{P%!{H2f1Q1Tf0!sx%2Q1Tf1!{#%!{H8RQ1S!{A$!{H1!t-$!x$%!z;%:!x\%!xy%!s+$=!s+$>!s+$?!s+$@!s2-A!s+$B!sJ-C!s\-D!sn-E!t$-!yS&!s+$!yH&!s+$HO4!#Hi+!#Er+B^Q2Wfw!#Hh/x!#Hh:4XQ32O2S4Y!#:\$4Y!vA'3CO2S4ZeQ4Zeg01CcQ4XQ2AQ3Fg01DmS4[Q1:O2S4\Q3IQ!s4$Q32Q1VO4S4]!yH$\O1S4^O3S4_O2S4`eS4aQ4`Q1NQ3CeQ3Ceg01ELQ2Wfx!t}0y!t}:Q4^O2S4beS4cQ4bQ1Ng01FVQ26f{Q2Wfy!sl0z!sl;2B!u<%G`S4dQ2?O2O1S4eO4S4feS4gQ4fg01HgS4hp,2fxQ26g01J4S4iQ2kQ2AQ2?Q2DQ2BQ2?O1O3S4jg01K>S4kQ3JQ4_Q4efz!tU&{!tU,S4lQ2Y!tV%Q2:!#Wr%2:Q1NQ1O!s2%O2dO3S4mf|Q2<g01LGS4nQ34Q2PO1S4o!wJ$GQ2`Q2bO1!s4-a!s7$!s90c!s40d!s40e!s4+33!s/'5!sF-h!sT0i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4/30!s40!w`$BQ3GO1O3!s$aS4p!#BQ$MQS4!vH$aQ3!{&$rQ2AQ4\Q4]!s/&!}Q+2b!$ic3!s%~!s%dU!#a?8!s$~1S4sO4!vU4!|d%Q!sB8c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!zp&4^!#3TD!s$CS4tQ2BQ4d!#4o%FQ4dQ4d!#;{$u!sA2!s%&GQ1:O2Q4[O2Q3G!sQ%vO9S4wQ3;Q48!#<n$NXS4xQ4!#d>%2S4y!u8$!s9+Q!sU$O4S4zO2Q1IQ4yg01ObS4{Q26Q!#<|$4TQ4jQ4kg01PdQ2:!#<o$g01R1Q1:Q4lO2Q4eO5S4|Q!#eQ&8Q4zO3dQ4Ug01RQS4}Q10f0O1Q10f1O1!#cs&0f2O1f1f0!#qQ%:g01RoS4~f3!#Nc$~f3!#mI$S5!#V1%!#m5%4~!$vg$!s/%0O2!sh&0f3O1!sA$!#m|%S51Q5!s\%0f4O1!t$$!sB&g01SYf2!tO%f0n20!#o6&12!s-%0i2I2b!#n\$Ii2J2b!#OA$Ji2K1n!s1$KS52Q!uW451pB112I!s+$J!s+$KS53f0Q18Q2;Q1PQ2:O1S54Q48!z>$:!wI%!uR$!sK%!uT$Q18Q54O2O3dO4i2L1HpB212LS55f4f3!u4&L!#sR-g01T=S56Q2Wf{!#C8/|!#E}:57g01UCS58Q4wO1S59!wZ%QQ2>!#SB$Q!${k$1VHS5:g01WQQ3Jg01XZO2S5;Q59!#uV$DO3S5<!#rT/}!x1'=!#J+,0!tw%Y^S5>Q26f}Q57Q4wO4!#u`1{Q4mf}!#u`$5?!#u`,!#jB$!u/$ZcS5@!u/&AO2O1g01[fS5BQ57f}g01\nS5C!sG&DO3!#tU%!$%D$!#t$&!#w4/!v[%|!v[0}!v[<EQ!vN0!uu2~!uu'F!uu2Q!up%~Q5E!up7|Q2;f~!up&G!up5EQ!uc%Q5BQ5Ef~Q!uQ:!#y]=}Q2;p+01!$kg$S5H!#y`-Q!s@,!#wy<!sJ$!#w|75IO!#|}/!vv-~!vv/!t4&!vy:J!vy?p+01A!v|'K!v|8!sI$Q5J!w#7~!ut&A!ut&L!w&5J!w&/!t>%!w,5!uO+!uA&!uR1A!uR<MQ59f1!uR51J!#5L$!uX&B!uX'N!uX<BQ5M!uX6!t^&!u[$B!u[&O!u[+1!u['M!u[/M!sv&!u[1!yZ=!t&&!t2$!$i1$S5P!y]4D!y]F!$iN7S5Q!y]0!w-+B!w-3C!w-<RQ59f3!w-86!w--E!w-'S!w-<E!tK&C!tK3D!tK<T!w^:C!vR&E!vR&U!vR+4!w^'T!w^/T!sS%!w^3!uI57!uI-F!uI'V!uI<F!uI&D!uI3E!uI<W!uI:D!uI&F!uI&X!uI+5!uI'W!uI/!tF$F!uI1!z#AF!t0&!$gW$S5Y!z#4H!z#FHf1O2S5Z!z&5[!z&0!vw29!vw$5ZO3S5\!vn<I!vn&G!vn3H!vn<]!vn:G!ud&I!ud&^!ud+8!vn']!vn/]!sS%!vn1!tj/J!tj&H!tj3I!tj<_!tj:H!tj&J!tj&`!tj+9!tj'_!tj/_!sS%!tj-!xXAJ!t-&!$e2$S5a!xX4L!xXF!$eO7S5b!#3Y0!v='L!v=&J!v=3K!v=<c!v=:K!u5&M!u5&d!u5+<!$'c'!sN&!t91L!t9<e!vm/e!t'%!vm0!tR3L!tR&N!tR&f!tR+=Q1P!#^,$5g!sH,O3S5hf0i2M1x!v=$M!sz&!s`3!u4+L!u43M!u4<iQ4o!u4+i!tC&BQ4qO1O3S5j!u<<M!u<&O!u<&k!tZ+>Q!u4%!s@%!xT'ef0O1Q5hQ52Q!#H>'QQ5g!#H6&P!#H62Q!#H6+g!#H6%!#H1$!~Y'!#a{$P!#a{,PO2dO3Q5gO3g01^2S5lQ19Q5g!z<$!u93O!u9&Q!u9&m!u9+@f0!s?,O3i2N1b!wA$NS5nf1Q2Qf0O6!sx5N!sx&!$fm$S5o!sx+?!|+&!$g/&g01^PS5p!|y>P!ss&R!ss&q!|y4R!|yFR!|y9r!|y'f@Q3A!yg'!ux-!t1&Q!t1/!%Wy\@O<S5s!tp01JfB!#;Y,Q!tv5S5tO2S5uf0Q3AQ5sQ5tg01^j!tT[!xb$f@Q2CQ4Up+01Kf8OA!tc%f:f1g01`:f1Q2C!sI%f0O5O2i2O2Hr!vK$Oi2P2r!$$/$PO4S5vO4O4i2Q3Hms!zZ$Q!z`%i2R4__rc!s4$!%J'$Qi2S4Hinv!s4$Sf1f0O2n211100001012!#RA%!sF$Li2T3Hf!tE%T!sSEU2H!t5%U!sRC!xd&!sL&0!sL-12M000i2V1e!u-$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpin!uy%Zi2[4Hsc!#wy$[i2\3Hs!v$%\!#9R6!$G+3Q2MQ4TO1Q2OQ!$Ea<!$E3-ei2]3H64!s6$]f0O1g01aFS5wQ2SO1Q2T!$?I$Q2^Q4TQ2_Q!$@\/5xQ!$@\+5wQ38O1!$@9/5xO4eQ39O6Q!$@#3!sc,O3S5yO4S5zeQ5zQ!$?z$3?Q5y!$?C2!sM%{eQ5{Q!$<j$!#r~$!#r;$4gQ4fQ!#q9+Q!#q4-4TQ!#q4+5|Q!#q/0!#pu1!#p[%Q!#pV%NO1S5}Q4p!#80&Q4rQ!#]{,!#]k,4vO9S5~Q5yQ48Q!#]63!s@$O4S60!#]6&Q!#]11!ti%!#\i/60!#\i$Q!#Xp<Q56Q57Q58Q5~O1S61!#X<7Q5:Q5;Q61!#X$+62Q!#Wl3Q!#Wg,5~!#>L'!#WS7Q5@!tA&3!#;T'7f}Q5C!s=&4O!#WDH5EQ!u+062Q!#V^?!tg/!#VJ7!t_-Ef~Q!tW:!|g6!#V30Op!#V3-!#UZ:5J!u45!#TnA!u7/!#TW7!u7-!#TW%!u:4!tL'MQ61!#T#,62Q!#SbB!tL/!#SH7!tL-!#SH%!tL2!vX7P!vX4!#S-'!#RU45RQ61!#Q},62Q!#Q`?5T!u+0!#Pn7!u+-!#Pn%!u+3!t:,!#PQ>5W!t:0!#O_7!t:-!#O_%!t:0!v>7Y!v>4!#OE'!#Ni462Q!#NU?5]!tr0!#Mc7!tr-!#Mc%!tr1!#Mc05_!sx0!#Lq7!sx-!#Lq%!sx-!uj7a!uj4!#LW'!#K~<5c!tX0!#K445e!tX/!#J\%!tX0!s`%!#JB2NO1S65p!#JB-66f!#=y$!#J==5iQ5}!t=%!#IP1!#I6/!t$%!#I6666!#I6/OQ65!#I6&N!#I62O!#I6'65!#I6=N!#I6,N!#I6$6!vt$lQ19Q65Q!#H@$O!#H@,!#G~0!wS$!%0/'!#Gy4!#G_0!sT$!#G_'!#G-F!sX$!#G-'5uf0Q!#D#$!#Cx-!#Cp-!s+$S!#BgGT!sLH!#C[c!#CV$!#CN$!#CG$!#C@$!#C7$!#C/$!#C$Q2D!#C$O!s/$]f0O1n10212N12001021112V1112K!tN$N!s+$P!#j9=qQ2;fs!t2$!te/=frO1!s>&!#M#<fsf!$h,?ei2^3K!$;K%^i2_3K!$;^%_!v{+0!wI9i2`3K2!#EY$`!wP7!sS1a3K2!s3%a!sSEb3K17!s3$b!sSEc3K19!s3$c!sSEd3K18!s3$d!sSEe2K!sR%e!sREf3K3!#w9$f!sSEg3K3!s3%g!sSEh3K2!tU%h!sSEi3K2!tU%i!sSEj3K1!xy%j!sSEk3K1!t$%k!sSEl3K1!s3%l!sSEm2K!tT%m!sR=i2n3HK'!|<$ni2o3Hop!sZ$oi2p2H!zr%pi2q2HK!s2$qi2r4regs!s4$ri2s2!sX&si2t1m!s1$to").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_DL2 : forall SV m ob idx hold bits regs,
  KR regs -> MEMI SV m ob -> 0 <= idx < DCN ->
  let here := code_at s (is_distcode s) idx in
  let op := code_op here in
  getr regs 13 = zw (DC + 4 * idx) -> getr regs 5 = zw op -> getr regs 14 = zw hold -> getr regs 15 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> op < 16 ->
  let idx' := code_val here + hold mod 2 ^ op in
  let here' := code_at s (is_distcode s) idx' in
  idx' < DCN -> code_bits here' <= bits ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x320)) : word) m s6u_rom) (mkst R (dd_pc (code_op here')) m s6u_rom)
   /\ KR R /\ getr R 13 = zw (DC + 4 * idx') /\ getr R 5 = zw (code_op here')
   /\ getr R 14 = zw (hold / 2 ^ code_bits here') /\ getr R 15 = zw (bits - code_bits here')
   /\ (forall r, reg_in r [5; 6; 7; 13; 14; 15]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here') /\ 0 <= bits - code_bits here' < 64.
Proof.
  intros SV m ob idx hold bits regs HK HM Hidx here op H13 H5 H14 H15 Hbits Hhold Hop16 idx' here' Hidx' Hcb.
  pose proof (distcode_cells C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (code_op_range here) as Hop. change (code_op here) with op in Hop.
  pose proof (code_val_range here) as Hval.
  pose proof (Z.mod_pos_bound hold (2 ^ op) ltac:(apply Z.pow_pos_nonneg; lia)) as Hhm.
  assert (Hidx'0 : 0 <= idx') by (subst idx'; lia).
  pose proof (ctab_read_val s6u_segs m DC DCN (code_at s (is_distcode s)) idx (DC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (code_op_range here') as Hop'. pose proof (code_bits_range here') as Hcbr'.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  assert (ZS : zalu ALU_SRL hold (code_bits here') = hold / 2 ^ code_bits here') by (apply zalu_srl_small; lia).
  assert (HB : 0 <= hold / 2 ^ code_bits here' < 2 ^ (bits - code_bits here')).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
  assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) op) (-1)) = hold mod 2 ^ op).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof (dc_pos_even C) as [HDCp HDCe].
  pose proof HK as HK'. kr_destr HK. clear_layout. clear HM. unfold dd_pc.
  destruct (Z.eqb_spec (Z.land (code_op here') 16) 0) as [Hz|Hz]; cbn [negb].
  - symex s6u_segs fastC6 30%nat [false; false; false; true; false; false] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(31, EVar 32%nat); (13, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (5, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
       (8, ELit (-1)); (25, EXor (EVar 32%nat) (ELit (-1))); (17, ELit 31); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [DC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x320)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits s6u_segs m DC DCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op s6u_segs m DC DCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    all: try rewrite Hmask. all: guards.
    all: match goal with |- @ex _ (fun _ => msteps _ _ _ /\ _) => idtac | |- ?G => idtac "LEFT_DL2a" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (5%bv : reg) as A5. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A13, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A5; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
  - symex s6u_segs fastC6 30%nat [false; false; false; true; false; true] [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(31, EVar 32%nat); (13, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (5, EVar 34%nat); (14, EVar 35%nat); (15, EVar 36%nat);
       (8, ELit (-1)); (25, EXor (EVar 32%nat) (ELit (-1))); (17, ELit 31); (19, ELit 63)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 65536); (38%nat, 256); (39%nat, 256)] NoRegions
      [DC; idx; op; hold; bits; code_val here; code_bits here'; code_op here'] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x320)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side.
    all: lazymatch goal with
         | |- @ex (list byte) _ =>
           first [ eapply (ctab_read_bits s6u_segs m DC DCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia]
                 | eapply (ctab_read_op s6u_segs m DC DCN _ idx'); [exact Htab | lia | rewrite Hmask; subst idx'; lia] ]
         | |- _ => idtac end.
    all: try rewrite Hmask. all: guards.
    all: match goal with |- @ex _ (fun _ => msteps _ _ _ /\ _) => idtac | |- ?G => idtac "LEFT_DL2b" G end.
    exists R. split; [exact Hms|].
    split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (5%bv : reg) as A5. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
    split; [rewrite A13, Hmask; f_equal; subst idx'; lia|].
    split; [rewrite A5; f_equal; lia|].
    split; [rewrite A14, ZS; reflexivity|].
    split; [rewrite A15; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [fr_weak Hfr|]. split; [exact HB|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_BADD : forall SV m ob regs,
  KR regs -> MEMI SV m ob ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x744)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_inflate_fast + 0x768)) : word) (brk_mem m ZP S BAD (Some MSG_invalid_distance_code)) s6u_rom)
   /\ (forall r, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof.
  intros SV m ob regs HK HM.
  pose proof HK as HK'. destruct HK as (K2 & K10 & K11 & _). clear_layout.
  symex s6u_segs fastC6 10%nat NoDirs NoReads (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x744)) : word) m s6u_rom) R HR Hfr Hms.
  all: try side.
  symex_reg HR (13%bv : reg) as A13.
  destruct (brk_msg C SV m ob MSG_invalid_distance_code R ltac:(rewrite (Hfr 10%bv eq_refl); exact K10)
              ltac:(rewrite (Hfr 11%bv eq_refl); exact K11) HM ltac:(rewrite A13; reflexivity)) as (R2 & Hms2 & Hfr2).
  exists R2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
  intros r0 Hr0. rewrite (Hfr2 r0 Hr0). exact (Hfr r0 Hr0).
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
