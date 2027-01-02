                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uA () := KReplay.lz_vm "#$gLI47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sr+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!ur<6option!sH/!uH4Z00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2E16MemRel5cellsC:!soZ4D17b3D6U6Segs6u8s6u_segs!wQ>Z!v_/!uo23nat!sEC1!vU25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!ta@1!s`>t!sB<3pow!wKf6mapped!t5=mul!uk82eq00C8!tOZ8PropExec4getrC<!xrc:FillWin6uA3FXG4Walk4hlRP!vA_:SymEx2Expr2zw!vA=add!u8}NK!~'D1K!wg74True01C!se@4BvWf!}9\8ZlibSpec6zmodel<DeflateState9ds_w_size!wJ`!v5&Mem5fp_sp!ssj4fp_S!sr_8DSLayout8dsl_SIZE!thnW!thip_wind!#3-`!wG2PV!tih6p_prev!tgnHD!tgkhead!{yy<ds_hash!{|o7fp_strm!utk!srdZ!z<'z!{~q5fp_IN!tih5zp_in!xRl6ZIface7arr_len!yRy8cs_input!t,y7ds!xi%!t+l!x$'!v@$wf_wsr!xxnwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{?o!u34a!u3z;cs_avail!u4|8wf_inlen!#CM<sub!sC<>pow_pos_nonnegI!#BO<!#I~<:pow!sf&!#K+;4list01I4!sj&9micromega:ZM!s1';!t#%!v:$!#O0=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#R6<!v>%1K!#UfB2!t3E4!t}I5!x9<8B!v;&!sH6!{f-CZ!sT$Checker_soundK!#QZ:!uP=!#[+$1!t:A=!t:0C!{X<4findC!tS78eq_ind_r!~w<6modulo!sF<9mod_small!#@Awget!s~s8arr_ini!t#t<!u#&!t'q;LmatchModel2pb!#@5^!#YM%<cell_read_at!|HE!}xF5!|kI!#3\E7!ze86!ze%!urf4cell!{S=of_nat!#\B9x!#\Bf3rdn!#4~C1!#f\:?!s<26BvBase=bytes_le_to_Z!va,7Classes9MorphismsFtrans_co_impl_m!s>&!sY5?Relation!s6&=eq_Tran!#fE$!t1?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sUM8symmetry!t$IS!sT%ic!#eT?3I!z-[6CatSim6msteps!#d;gmkst!#b%{PC!#6/[!#k227s6u_rom!#Gs<eqb!u?y5hlPCX!w2\7CatExec6w!~-$!~cSZ_to_le_!sc%!uWx3sh!#^V_9!#i+$Tac6reg_in!#K3A2!#AWA2!xS<4lan!#mP=lt!#<8_!#kD,6szwrap!t9<8eqb_spec!#I|;7reflect00!ud,5Lists7ListDef6Forall02I!#;H^!u&%8sidecond!#u~a!st'c_denot!y+i3mkEC!vF;3app!z;jNoVals!#[9i3fam!#Vyx9ds!#jDe!v}-F0'K!yYo1K!$#m?5Instr;branch_!sX$5K!},i4e!#Er$!sto2!stp9!stp1!w~p!wLq>!xtT!#T_6!#\3:2!#J{C5Psatz06!sOK4!#KN=3Pol!#X&E!sp&!u>O!#ZeF3!#:3i2!$%l=7add_0_r!#9cB1!#8me9scs!#8nn=!tj%_of_rev!#YN73and!u2a!t=,7pins_ok!#`O<prod00I!|\o0K!t<A1!y:kv!#CQi8vb_goals!vE<3nat00!#Xaw8wb_range!#Ygxwb!u+yp!u+'!x:i3vf!{Yj8f!x;&!|Pjrg!su$!#F7e6region00K!srm!#87K5!sOK7!#64e7flat_ok!#G0<s!#^Ka!u|&sok!t5@fst!#Q;J>Riscv!sE+8store_ok!#_R<to_na!#8fi>symex_!tC+!ws5;Zify!#Yw%;rew_iff_rev!#`z2Peano2le!#r37!sk/5mkre!#b%34Znat5Nat2Z6inj_le!$:B@;bv_unsigned!t?B7!u+&!sMB9and!#`f$!sOB6eq!su%!#<358!v<%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w8E!#Ohk8!#4F%!#5=i;!z>&oun!$Aey3fwC!tzi4RVal!#6Be9sym_state!#Kc`!#A736!stp=!stp;!stp<!stp4!#<Sfsentry!#<Sh!sr&1I!z'p!#]Mf3run!~Xj!uZ$!ti%!#<7;6length!$Vt=N00!#8w@5bv_eq!#?Cfregs_ok!#>~g_reg!#DXjchanged!stjsr_pins!u\f5sr_i!#BMginv!w?i4s_pc!snf9mem!#TMd!vF+_log!$-j9x01!$,W;tra!woh6s!$+^$3!|V%7tactics<f_equal_hel!#>|i:!#n{$_sub!uL83not!#[4E7!$#O75False00!#?-x<slide_val_eq".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition FR : Z := 272.
(* 1.4 UBSan: fill_window 96 + read_buf 48 + adler32_z 128 = 272 bytes of stack (1.3.1: 80 + 48 + 128 = 256) *)

(* [comment removed for export] *)
Lemma bs_check_ok : forall bs ws, - 2 ^ 62 <= bs < 2 ^ 62 -> 0 < ws < 2 ^ 16 ->
  szwrap 64 (bs mod 2 ^ 64 - ws) = bs - ws /\ szwrap 64 (bs mod 2 ^ 64) = bs.
Proof using .
  intros bs ws Hbs Hws. split.
  - rewrite <- (szwrap_mod 64 (bs mod 2 ^ 64 - ws)) by lia.
    rewrite Zminus_mod_idemp_l. rewrite szwrap_mod by lia. apply szwrap_small; lia.
  - rewrite szwrap_mod by lia. apply szwrap_small; lia.
Qed.

(* [comment removed for export] *)
Lemma even_plus_shl1 : forall p i, p mod 2 = 0 -> 0 <= p -> 0 <= i -> (p + i * 2 ^ 1) mod 2 ^ 1 = 0.
Proof using .
  intros p i Hp H0 Hi. change (2 ^ 1) with 2.
  rewrite Z.add_mod, Hp, Z.mod_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Definition BSI (s : deflate_state) : Prop := ds_strstart s - 2 ^ 62 <= ds_block_start s < 2 ^ 62.

(* [comment removed for export] *)
Record ub_pre (S : Z) (p : ds_ptrs) (zp : zs_ptrs) : Prop := UBPRE {
  ub_S8 : S mod 8 = 0;
  ub_S1 : 0 < S;
  ub_strm1 : 0 < p_strm p;
  ub_strm8 : p_strm p mod 8 = 0;
  ub_hd2 : p_head p mod 2 = 0;
  ub_pv2 : p_prev p mod 2 = 0;
  ub_inp : 0 <= zp_in zp }.

End FXG.
Ltac open_ub HUB :=
  pose proof (ub_S8 _ _ _ HUB) as US8; pose proof (ub_S1 _ _ _ HUB) as US1;
  pose proof (ub_strm1 _ _ _ HUB) as UST1; pose proof (ub_strm8 _ _ _ HUB) as UST8;
  pose proof (ub_hd2 _ _ _ HUB) as UHD2; pose proof (ub_pv2 _ _ _ HUB) as UPV2;
  pose proof (ub_inp _ _ _ HUB) as UINP.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.   (* [comment removed for export] *)
Variable ROM : (word -> option byte) -> Prop.   (* [comment removed for export] *)
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap1 : ds_wrap ds = 1.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
(* [comment removed for export] *)
Hypothesis HUB : ub_pre S p zp.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).

(* [comment removed for export] *)
Definition LF : franges :=
  [(sp - 272, 272); (S + 128, 4); (S + 152, 8); (S + 172, 12); (S + 5932, 4); (S + 5952, 12);
   (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, 24); (strm + 96, 8)].
(* 1.4 (      , as unit-d's plain port): (S + 5952, 12) = high_water (8 bytes at 5952) and slid (4 bytes at 5960,
   set to 1 by `sw s9,28(s2)` at        ); 1.3.1 had high_water at (S + 5944, 8) *)

(* [comment removed for export] *)
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6U_LO <= x < IMG6U_HI -> False.

(* [comment removed for export] *)
Definition fr_layout : list (Z * nat) :=
  [(8, 8%nat); (16, 8%nat); (24, 8%nat); (32, 8%nat); (40, 8%nat); (48, 8%nat);
   (56, 8%nat); (64, 8%nat); (72, 8%nat); (80, 8%nat); (88, 8%nat)].
Definition fr_vals : list Z :=
  [bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 22);
   bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 19);
   bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 8); bv_unsigned ra].
(* 1.4 UBSan: a 96-byte frame, s9 saved at 8(sp), word 0 unused (1.3.1: 80 bytes, s8 at 0(sp)) *)
Definition FRM (m : word -> option byte) : Prop := fields s6u_segs m (sp - 96) fr_layout fr_vals.

(* [comment removed for export] *)
Definition CSTL (s : deflate_state) : Prop :=
  arr_len (ds_window s) = 2 * ws /\ arr_len (ds_prev s) = ws /\ arr_len (ds_head s) = hs
  /\ cs_input (ds_strm s) = cs_input (ds_strm ds) /\ ds_wrap s = ds_wrap ds
  /\ ds_w_size s = ws /\ ds_hash_size s = hs.

(* [comment removed for export] *)
Definition RI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ FRM m
  /\ mapped m (sp - 272) 272 /\ mapped m S dsl_SIZE /\ mapped m W (2 * ws)
  /\ mapped m PV (2 * ws) /\ mapped m HD (2 * hs) /\ mapped m strm zsl_SIZE
  /\ agree_out LF mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fr_layout_within : layout_within fr_layout 96 = true.
Proof using . vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma RI_transport : forall m m' s s' (G : franges),
  RI m s -> CSTL s ->
  agree_out G m m' -> (forall x, in_franges G x -> in_franges LF x) ->
  (forall x, m x <> None -> m' x <> None) ->
  (disj_franges G S dsl_SIZE -> ds_window s' = ds_window s /\ ds_prev s' = ds_prev s /\ ds_head s' = ds_head s ->
     dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m S p s' -> True) ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6u_segs m' p s' -> dsl_prevA s6u_segs m' p s' -> dsl_headA s6u_segs m' p s' ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s') -> zsl_input s6u_segs m' zp (ds_strm s') ->
  disj_franges G (sp - 96) 96 ->
  RI m' s'.
Proof using HFW HLFimg ROM_local.
  intros m m' s s' G (Hz & Hfr & M1 & M2 & M3 & M4 & M5 & M6 & Hag & Hgr & Hrom) HC HagG HGLF Hgr' _
         Hsc' Hw' Hp' Hh' Hzs' Hin' HdF. open_fw.
  unfold RI. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - unfold zst. split; [exact Hsc'|]. split; [exact Hw'|]. split; [exact Hp'|]. split; [exact Hh'|]. split; [exact Hzs'|exact Hin'].
  - unfold FRM in *. eapply (fields_agree_out s6u_segs G); [exact Hfr | exact fr_layout_within | exact HagG | exact HdF | lia | lia].
  - intros x Hx. apply Hgr'. exact (M1 x Hx).
  - intros x Hx. apply Hgr'. exact (M2 x Hx).
  - intros x Hx. apply Hgr'. exact (M3 x Hx).
  - intros x Hx. apply Hgr'. exact (M4 x Hx).
  - intros x Hx. apply Hgr'. exact (M5 x Hx).
  - intros x Hx. apply Hgr'. exact (M6 x Hx).
  - intros x Hx. rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))). exact (Hag x Hx).
  - intros x Hx. apply Hgr'. exact (Hgr x Hx).
  - apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (HLFimg _ (HGLF _ HG) Hx).
Qed.

(* [comment removed for export] *)
Lemma zst_keep_S : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s.
Proof using HFW.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6u_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma zst_keep_W : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6u_segs m' p s.
Proof using HFW.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma zst_keep_PV : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6u_segs m' p s.
Proof using HFW PV2.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma zst_keep_HD : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6u_segs m' p s.
Proof using HD2 HFW.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma zst_keep_Z : forall m m' s G, RI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s).
Proof using HFW.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6u_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma zst_keep_IN : forall m m' s G, RI m s -> CSTL s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6u_segs m' zp (ds_strm s).
Proof using HFW.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(* [comment removed for export] *)
Lemma RI_updS : forall m s (off : Z) (w : nat) v s',
  RI m s -> CSTL s ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LF (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
  RI (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) s'.
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m s off w v s' HRI HC Hsc' Ew Ep Eh Est Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(S + off, Z.of_nat w)] m (wbytes m (zw (S + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (S + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 0%nat 1%nat. apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 1%nat 5%nat. apart 1%nat 6%nat.
  eapply (RI_transport m _ s s' [(S + off, Z.of_nat w)] HRI HC Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - intros; exact I.
  - unfold dsl_windowA. rewrite Ew. apply (zst_keep_W m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. rewrite Ep. apply (zst_keep_PV m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. rewrite Eh. apply (zst_keep_HD m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - rewrite Est. apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - rewrite Est. apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updZ : forall m s (off : Z) (w : nat) v st',
  RI m s -> CSTL s ->
  zsl_scalars s6u_segs (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) strm zp S st' ->
  cs_input st' = cs_input (ds_strm s) ->
  sub_franges LF (strm + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= zsl_SIZE ->
  RI (wbytes m (zw (strm + off)) (Z_to_le_bytes w v)) (set_strm s st').
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m s off w v st' HRI HC Hzs' Ein Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(strm + off, Z.of_nat w)] m (wbytes m (zw (strm + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (strm + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 0%nat 5%nat. apart 1%nat 5%nat. apart 2%nat 5%nat. apart 3%nat 5%nat. apart 4%nat 5%nat. apart 5%nat 6%nat.
  eapply (RI_transport m _ s (set_strm s st') [(strm + off, Z.of_nat w)] HRI HC Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold zsl_input. cbn [ds_strm set_strm]. rewrite Ein.
    pose proof (zst_keep_IN m _ s _ HRI HC Hag) as K. unfold zsl_input in K. apply K.
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updW : forall m m' s w' lo hi,
  RI m s -> CSTL s ->
  agree_out [(W + lo, hi - lo)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  0 <= lo -> lo <= hi -> hi <= 2 * ws ->
  arr_len w' = 2 * ws -> cells s6u_segs m' W 1 1 (2 * ws) (arr_get w') ->
  RI m' (set_window s w').
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m m' s w' lo hi HRI HC Hag Hgr Hlo Hlh Hhi Hlen Hc. open_fw.
  apart 0%nat 2%nat. apart 1%nat 2%nat. apart 2%nat 3%nat. apart 2%nat 4%nat. apart 2%nat 5%nat. apart 2%nat 6%nat.
  eapply (RI_transport m m' s (set_window s w') [(W + lo, hi - lo)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF. cbn [in_franges]. do 6 right. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - unfold dsl_windowA. cbn [ds_window set_window]. rewrite Hlen. exact Hc.
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updHD : forall m m' s h',
  RI m s -> CSTL s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells s6u_segs m' HD 2 2 hs (arr_get h') ->
  RI m' (set_head s h').
Proof using HFW HLFimg PV2 ROM_local.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 0%nat 4%nat. apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (RI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF. cbn [in_franges]. do 8 right. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. cbn [ds_head set_head]. rewrite Hlen. exact Hc.
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
Lemma RI_updPV : forall m m' s pv',
  RI m s -> CSTL s ->
  agree_out [(PV, 2 * ws)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len pv' = ws -> cells s6u_segs m' PV 2 2 ws (arr_get pv') ->
  RI m' (set_prev s pv').
Proof using HD2 HFW HLFimg ROM_local.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 0%nat 3%nat. apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (RI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI HC Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LF. cbn [in_franges]. do 7 right. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (zst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fwC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrU.f_fill_window + 0x68)); (addr! (AddrU.f_fill_window + 0xb8)); (addr! (AddrU.f_fill_window + 0x124)); (addr! (AddrU.f_fill_window + 0x150)); (addr! (AddrU.f_fill_window + 0x17c)); (addr! (AddrU.f_fill_window + 0x1a8)); (addr! (AddrU.f_fill_window + 0x1b0)); (addr! (AddrU.f_fill_window + 0x1c8)); AddrU.f_read_buf; (addr! (AddrU.f_read_buf + 0x60)); (addr! (AddrU.f_read_buf + 0x94));
       (addr! (AddrU.f_fill_window + 0x20c)); (addr! (AddrU.f_fill_window + 0x294)); (addr! (AddrU.f_fill_window + 0x348)); (addr! (AddrU.f_fill_window + 0x364)); (addr! (AddrU.f_fill_window + 0x408)); AddrU.f_memcpy; AddrU.f_adler32; AddrU.f_crc32; AddrU.f_memset;
       (addr! (AddrU.f_fill_window + 0x440)); (addr! (AddrU.f_fill_window + 0x43c)); (addr! (AddrU.f_read_buf + 0xf0))] [].

(* [comment removed for export] *)
Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [comment removed for export] *)
Definition shv (m : Z) : Z := if m <? ws then 0 else m - ws.

Lemma slide_val_eq : forall mv, 0 <= mv < 65536 -> 512 <= ws <= 32768 ->
  Z.land ((if mv <? (szwrap 32 (mv - ws)) mod 2 ^ 64 then 1 else 0) + -1) (szwrap 32 (mv - ws)) = shv mv.
Proof using .
  intros mv Hm Hws. unfold shv. rewrite (szwrap32_small (mv - ws)) by lia.
  destruct (Z.ltb_spec mv ws) as [C|C].
  - rewrite zmod64_neg by lia. destruct (Z.ltb_spec mv (mv - ws + 2 ^ 64)); [|lia]. apply Z.land_0_l.
  - rewrite (Z.mod_small (mv - ws)) by lia. destruct (Z.ltb_spec mv (mv - ws)); [lia|]. apply Z.land_m1_l.
Qed.

Lemma shv_shm : forall mv, 0 <= mv < 65536 -> shv mv = shm ws mv.
Proof using HFW.
  intros mv Hm. open_fw. unfold shv. rewrite shm_small by lia.
  destruct (Z.ltb_spec mv ws), (Z.leb_spec ws mv); lia.
Qed.

Lemma shv_range : forall mv, 0 <= mv < 65536 -> 0 <= shv mv < 65536.
Proof using HFW. intros mv Hm. open_fw. unfold shv. destruct (Z.ltb_spec mv ws); lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition hlPC (hd : bool) : word := if hd then ((waddr! (AddrU.f_fill_window + 0x124)) : word) else ((waddr! (AddrU.f_fill_window + 0x17c)) : word).
Definition hlPCX (hd : bool) : word := if hd then ((waddr! (AddrU.f_fill_window + 0x150)) : word) else ((waddr! (AddrU.f_fill_window + 0x1a8)) : word).
(* 1.4: the prev loop exits at the slid store `sw s9,28(s2)` (       ), walked by hx *)
Definition hlRP (hd : bool) : reg := if hd then (13%bv : reg) else (12%bv : reg).
Definition hlRN (hd : bool) : reg := if hd then (12%bv : reg) else (13%bv : reg).

Section SlideLoop.
Variable B : Z.
Hypothesis HB : 2 <= B /\ B < 2 ^ 63.

Local Ltac hl_run pc dirs k a F pins :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs fwC 14%nat dirs [RVal (EApp1 F (EVar 33))]
    pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 16)] NoRegions
    [B; k - 1; ws] NoVals (fam (ds_window ds) a a (cs_input (ds_strm ds))) F0'
    (mkst regs pc m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split;
      [ exact Hms
      | split; [ symex_reg HR (13%bv : reg) as A; rewrite A; change (2 ^ 1) with 2; rewrite ?szwrap32_small by lia; f_equal; lia
      | split; [ symex_reg HR (12%bv : reg) as A; rewrite A; change (2 ^ 1) with 2; rewrite ?szwrap32_small by lia; f_equal; lia
      | fr_weak Hfr ] ] ] ]
  end.

Lemma hl_step : forall (hd : bool) regs m (g : Z -> Z) k n,
  cells s6u_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) -> n < 2 ^ 31 ->
  mapped m B (2 * n) ->
  getr regs (hlRP hd) = zw (B + 2 * k) -> getr regs (hlRN hd) = zw k -> getr regs 10 = zw ws -> getr regs 20 = zw 3 ->
  1 <= k <= n ->
  exists R, msteps s6u_segs (mkst regs (hlPC hd) m s6u_rom)
              (mkst R (if k - 1 =? 0 then hlPCX hd else hlPC hd)
                    (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))) s6u_rom)
    /\ getr R 13 = zw (if hd then B + 2 * (k - 1) else k - 1)
    /\ getr R 12 = zw (if hd then k - 1 else B + 2 * (k - 1))
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HB HFW.
  ltac2:(KReplay.run1z (kr_t_FillWin6uA ()) [] "#+Z\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000Pg001<S11g001ZS12g002?S13g002dS14O1O1S15O1S16g003IS17Q11Q13!s%4!sR$O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003lS1?Q!ss&8!s_%@O1pB1000g004NS1AQ1A!s7%Q!s2$g004lg0065S1Bf3p,1Bg007GS1C!tP,S1Dg007eS1EQ1Eg008DS1F!s@%Gf0f2O7!sq%8cS1Hg009>S1Ig009ZS1Jf0O2S1Kg00:8S1L!sV$2O2Q1HQ1IQ1Jf5f1O1O2Q1L!s1%Q!tJ&!s%>;!tK%MO1S1N!vC%!vI'OO1S1PO1S1QO2O2!uc%i201ipB1120Q1Lf2g00:TS1RQ1D!t<$2!s%-!ui&SO1S1TO1S1UO1S1VO2S1WO2g00;1f6!vG&<;S1XQ1Df3O2O3g00<XS1Y!wU%=2S1Zf8g00>9S1[f9O1!se$?TS1\g00@^S1]p,1BQ!si%5O2S1^O2O1O3Q!sk$Q1Zf9g00A;S1_f:!vC%\f6!sH1:g00BVS1`Q16!vY'!yt$aO1S1bg00C9S1cg00CUS1d!sL$bO2dO3!su$g00D8S1ep,2ds!uq%f!t,/;Q!t$0a!sI%gQ1cQ!ss&g!ss,!vk'!vb&hO1S1iO3!xZ'C!s@$f9O2Q1If9f8O2!v1$EXQ1B!xe42!xh72!s/1!t:,jO1S1k!xz/O1S1lO1S1m!s<3n!t:72Q!sO5o!tc:2Q1l!sR1O1S1p!sT78!sJ1qp,3memp,1Sp,2spp,1pp,2zp!wF$p,3HFWO<!vO'q!sJ$!vM$!s0$Q!zq0!zW$rO1S1sO2S1t!vl&Fe!vl$nQ1oQ1pQ!tARJp,1S!t@$Q!z]$Sg00H!z8$!t-'I?!t-\LQ1Jg00JKS1up,1p!{9%IQ1]Q!s7'!{t%Q!zO,2S1v!tM/KY!uU`g00LfS1w!tM3!s7&Q!t;1N2!t;cO?S1x!t;3x!ub/g00PKS1y!ug+!tO/Qn!tOcS=S1z!tO3!s7&g00TI!t=/UW!t=cVdS1{!sI$!#7{%!t>$!s8'g00Wo!#8{$YGg00ZfS1|!#4%,}O2S1~!t`/\!xz-Q!vC+!s,$g00]a!t~WS20O4!#4C,NO1S21!z202!vI%!tH,CQ1OO1S23O2S24!ti$^n!ti<Q!t024!sH/!wM&!s5'Q!#:H$g00`K!swC!w'&agQ!vU/25!se$cH!t^IJg00dd!sh16!wr%26!#3i,:O1S27O2S2!#7O&fF!toF]Q25Q!sw%~O2fCg00geS29fF!v%'O2S2:g00hBS2;!t<$sO2S2<!#3#$Q1DO2S2=!tz%!sB$!s?'t!#=g&!s+%S2>!sK'!sY$?g00hjS2@g00iFS2A!t&%f1O3pB0000i212HapB0121S2BQ2?Q2@!si'!t'/!sF$CQ1ci226__sat3pB2122i23!s6%4!s6$3S2D!si$!#B'%ijS2Eg00jJS2F!{U$k6S2GQ!s3'VS2H!sP%l4S2IQ1Af2O2S2Jf1g00lRS2KQ1AO1O4S2Lg00m0S2M!s8$g00mNS2Ng00n2S2O!s;'n]S2Pg00o<S2QQ2Qg00o\S2Rg010<S2SQ!sQ&Q2PQ!sG$Q!sB%`S2T!sB:1DS2U!tt$11oS2V!uT$!x$,Wg012RS2Xg0139S2Y!sF$4O2S2ZO4g013\S2[O7S2\Q!t29Q!t,$Q2ZQ2XQ!sf&3!t-+]O4Q!sf%^O7g014<S2_Q2QO1Q!uE9!t4B!u6%JO2S2`Q!u+$4^S2a!tP'WO3S2b!tB+c!stBbg015AS2dQ!tw+O7O8g015h!s^,RO2S2eg016Jf0f2g017<S2fQ10g017VS2gO2S2hQ1Y!s9%86!#G>$Q2gO3dg018b!u+%f1O3O4S2ii244__ff!z5$4i258__varmap!s8$5i265__wit!s5$6i274__x1!{R$7i284__x2!s4$8S2j!zo%!#Bv10O2S2kQ1If0f1!#Hr/Q29f1!xr/lO2S2mQ1LQ2l!#IF$!|I-7!s+$8S2nf0fGfHf>O3i297__arith!to$9i2:;liafast_de!u;%:!tA-fGQ2:O1S2o!#4H%o!#5~'19AS2pQ1AfHQ29fG!tg/qO1S2r!uR$Y!{%%9_S2sf0!sd$fIQ29fH!sW/tO1S2uO3i2;1z!v>$;g01:?S2vQ2rQ1QQ!~@+2E!}~$Q!~-&Q!}v%!sl$wQ!}]&Q2N!yT9!zxW`!|-$Z!zZ+x!|^Ed!{V'QO2!z]+S2yQ!|Q+yO8Q2eQ2i!y`%!yT%!yK%!yC%S2z!y2'KQ1L!vY&O2S2{!wd,!ul$|Q1Lf!#:^&!xo/S2}f0f!yM$I!w3/~O1S3!{O$!xs%!xd&3g01:b!wu%<:S31Q1AfFfHO3S32Q2q!sG$=S!s<&Q2qO4O6!xO+?0S33Q!sO%2Q2rO3S34eQ34g01@HQ1BfJQ!#N$+2t!#;$,!te%35!uU$36Q1GQ2uQ33Q!tQ%GfIO3Q2tO2S37!xv,!xy7L!xo,!wi>g01AXS38!wt%g01B;S39!#4T,DO2S3:Q!#4L%]!#4L$3;O3O3S3<g01B^S3=Q!sh'Q!sc%3;g01CES3>!s4$:Q11!uR%3S3?!sb%@!x{&!xiA!~~%!uZ&!v~$Q1]f0!#Hb%2l!vF%!s;,2lQ!v['BO3!~[/f0fJp,1B!xX1!sz+!#RV+!v}$O2Q36!xT$ChS3C!sJ5~!#4=$Ag01DDQ1Bf!zU$GfKQ29fJ!x:/DO1S3EO5!~%%fGQ2~!x$&2jQ2nf0fJfKfAO3!z@02!y8/~!uK+Ff0O6i2<1H!sN$<Q2p!w?$u!v>+f0Q2sQ30!yk'X!tZ$8O1g01ELS3GQ1GO1S3HO2!s$$3!tf%!so5Q30f0!sE,f!sE%O2Q2s!sM$QO2Q2v!s1%!uG'zQ2}f0Q3Ef3!|`3O6Q37f0O6O8g01ElS3IQ2GQ1@O1S3JQ3J!~%$YQ1?Q3JO1S3Kg01FFS3LQ1BfKQ1\Q3FO1Q1GO4g01GLQ3!#Zh$3M!#Ut%Ag01GnS3Nf0O1!|B,HfJO3!ww%3O2i2=2bs!uK$=O2!|Qg!{b&3@Q3:O3S3OQ!{v6:Q2]O3O3!{[]Q3B!}D$!{f-!#;Z$!{M4K!{M>Q3F!sl'!#[0,I!sn%!xr&!sA0J!{N&!#Yv+NQ1[fO!#JS$\f0O1!y:'fDQ1]!sd-3D!zu&!#3L%Pf0!#5{%!sn$MQ1[fN!sn&Q3PO1O3!#:y=w!wSO2bQ2WO3Q3=!#:L+!w:A!w1029f0!}y/Q!s3,!{y%1127f0fMO1!w+929fK!sZ,!sd-K!zj'!sL&L!sL7S3RfLO3g01Hk!vK$YQ1=O1S3Sg01I^!s3$Q1ZfPQ1_fQ!wP'MO1Q1\!s~&M!st/T!s3/U!~h$JN!tR$=i2>1a!uF$>S3Vg01K;!s?%!tt%O1Q3SO4S3Wg01KbQ3VQ!s1$LX!sL&!ta$MO!ta$O4O3!tW$Q3Ug01N>!vr+!tA$Ni!sw&UfM!~f$7O7i2?5lemm!#Lp$?f0fEO2!y9,OQ1_fP!y9+R!y91!}i_@!}[,!}a22]!}~$O3!#;H$g01OXS3X!#J-'1S3YO2!~$]3B!|4%!}{$f1!|&$O2Q!s{%!~$2O!#:OE3T!|t+!}3-fM!t#1Q!#:b229fN!y,/Z!sl+AQ3IQ1>!s%$Hg01P6S3[Q1Bg01Q?S3\p,2fxfSg01RFS3]fTO1fRg01SaS3^O5S3_Q!sK'0Q10Q1=g01U2S3`Q29fP!tC/aQ1JO2g01UOS3bfTO1Q!sw%n010!s#$20000S3cg01VkS3dfRQ1\f1!yg$X3S3eQ1Gg01Y0S3ffQQ3aO1S3gO1!uj%^O5!#fj%!yh'0!#gc,kO1S3hQ1cO3S3iO2S3j!|O$0Q1AfT!#>-03a!#<n$kQ3ai2@2hdn0112@!tq'!#ix$!t7:3Q1j!yP%l!t<&mO2S3n!t</3aQ3k!sz77Q16O1S3o!t&$0g01ZJS3pf0g01[WS3qQ3oQ3mQ!s/&i!s/&!tL0SO1S3rO1S3s!tO$!sJ4TO1S3t!sB%2EQ3oO1S3uO3!s$%S3v!wl$\7S3wO3S3x!u^,2f!x8$yQ1ZfUf1!{'&000i2A1r!{0$A!vY%zO2i2B1R!{z$!{<$012;!zW%g01\WS3{!{&$0!s7%]5S3|fOQ3ZO1S3}Q2sg01]RS3~Q27Q29Q3}!#^_-O2S40!#Gp,;O1S41O2S4!#r<%!z5%Q1J!ys1Q3X!#7#&40!{f4Q!{a$Q!{:03cQ!zG&!}=/a!#C&&43O1S44Q!zZ$f!zH03z!um&!uu2!#@;+MfOO3Q3ZO2S45!tZN!t>'Q!vb-Q3|f1Q2sQ!vP'f1!vO36Q!v<N6!#>d%!uC=!#>~$3}Q1AQ2{!#>T%7Q45f6O6!#Tj+45O2Q1LQ45!#Nh%!t~$!yh'SQ1[f0!#8C&1]Q43!#4z$!#sk/TQ1_!#wM&!#;;&!#==,S47!s3,!s`$!vg6!vd&VQ3]f3O1fU!uQ$!#4l2Q!#4g$S!t'/8Q1JO2Q3bf3!#4b$3!#4b2Q3dfU!y9148!y9&O1!ws8!xt,RfTO3Q48O2S49!x0/Q49!x13:!x1O:!x11!#4_'!#5P-3!#5P048!t6%;Q48!#5J>!#4}-3Q48Q4;!sU63oQ!#3D'!#3;$X!#3;-!#36+!yr,i2C2HN!s@$Ci2D2HP!s2$DfS!x|,RQ1[Q2g!x}-!#;0/O!x&,!#Ei-O1S4<!yk/SQ1_!sm13a!y]/S4=O3g01^`Q47!#`P$4>g01_BS4?!#=0%!s?%3Q3!sJ+O2S4@!y\&R!y\/!#a;%4BQ10Q!sg,!ys$3S4C!zr>YQ1`Q1<!#8/&3!#~p0!s8/!s2'3r!#xD,4DO1S4EO!#y$24F!#:?$4GfX!{s8f2!tG4!#yz-2Q!s{7H!s{&IQ4G!|45X!|4129fV!vC/J!|CKUfWO3S4KQ4!vs$L!|F1L!|F3M!|FOM!|F%S4N!|I;!|A0!xc$O1S4O!|054JO1S4P!{r8[!{r5S4Q!{u1f1!y>&29f!#IO,!yJ&Rg01_eS4Sg01`FS4Tg01aTS4UQ1BfWg01b`S4VfXg01cjS4W!vc$qQ1A!u5$!s0$Q29fU!wH/X!s>&!#pw+2EQ1AO1O3S4YO3!{y$dGS4Z!s0$eTS4[g01f_S4\!sX'!wi%TfVO3S4]Q4]Q1}O4g01h?S4^O4S4_O3S4`g01iIS4aQ3wg01jWg01kIS4bQ4bg01lWS4cQ1E!s%|GO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1g01meQ!us%52O1S53O1S54!#4L,2S55g01o3S56Q1D!x&$57Q56Q1hO1S58O4S59Q3qQ4Tg020AQ55Q1JQ1Gg021O!uv$FO1Q54O2S5:O4S5;!sT%Q!wV&22]S5<Q54!s{$JO1O4S5=Q2EQ4T!x|$5>O3S5?!#Na$p-!$79%Q3qQ2Fg023OS5@g024;S5!#tM$24dS5B!s1%5M!sR$YO2S5Cg025nS5D!sh$GO2S5EO3S5FQ!s_$Q!s?&!u$%O2S5G!s9'FO2S5HO3S5IO3g026WS5JO2!#P8&O3S5K!#P=7N!#j,T3;Q3=Q2`!#j,&5L!#iK+!#k;l3:!#k;05Mg027CS5!t18f4O6S5OO7S5P!t\,!#t=EhO2Q2XQ3O!t6+QO8!#k`B!#R>$i2E4__p!#r9$E!xf,!#4V%l!#4J$5R!#D0&Df!wz$Sf3O2S5T!s:$h!#Rt%2!#8R%3!#40,5UQ35O2S5VO2S5W!#\=$5X!#|i0!#SA-!s+$Ef0Q1L!#7=$tO2S5YfWp,1Bf2p,2HBO5!#S]0Ig027gS5ZQ4_Q58O2Q!s1&7!|j%[eQ!#6D%!s<$9O4S5\eQ4S!|/$`Q5;Q5>!#_$34X!#J5&5]!x;$IQ!#cs-3KQ!#cf$Y!#R5%Q1GO4Q!#cY+Q!#cT%4[Q!#6K2VfXO3S5^Q5^Q1}!}u+29fW!vZ/_O6O3!#95%=!#Hx&f<Q1]Q5]!#T-%291S5`Q5]O1O6!tr<!#=?%!v6$VfYQ!#9484JQ!#8c$Q4ZO3!u/14KQ4KQ1}O4Q4^O4S5aQ55!#:Z$2!ur=5ZQ5aQ5:!#f?$!u?'!wU1;O4eS5b!wU-!#4F'f!#Jz$A!x>'4!xI,!#4t%2O3S5c!sw1=O4eg029R!sv%O2S5dO6O6O6g02:3S5e!sR+!#5z$59Q5?O3O4S5feS5gQ5fg02;@S5h!si$!t&$XQ5aO3S5i!s['=!s/';!sm,!#6N'O3S5jO3S5kf0O4Q!tA%X!v'$kO4S5leS5mQ5lg02<TS5n!#FG+ZQ3iO2S5o!#G435_!#G$15p!#W`1ZQ3mO2S5q!x]'_!#G%/5rO3S5s!sY2!#VI%bQ1cO!~4$tQ1fO3S5u!sO9g!sO+vQ1iO3S5wQ2@O2S5xO2S5yO2f7Q5nQ5sQ5yf6!s1$uQ5xfO!s1$wQ2@fNQ1cO4O4S5zO4!$2k%!t7$!um%!ze%Z!ze:5_!ze=!|b'!ze+{!~d%1S5|!vK/!vA%5ZQ5{Q4b!#;^&!vJ&!}3$}!s\%~!s\0t!s\-!#=g$3O1S60O1S6!#Qd&!sT,v!sT,58!sD&2@O2O2S62!s,%3eQ63eg02<oS64Q5{fZQ3qg02>=S65!#<L$>]S66O2S67g02?kS68Q1AQ66Q3hQ57O4Q3qQ67Q!s=,lQ5}!s=51bQ61!s=6gQ58O4Q2EQ67!zy&69!s,%:O3S6;eS6<Q6;Q5n!#8T&!#w4%S6=Q5YO2S6>!s@$!$'g,X!#4v,6?O2S6@Q1LQ6?Q1WO2S6AO2S6B!s\0!$;8-6CQ1!#Im,!#[b,9O1S6DO2S6EO2S6FO2S6G!z>%6HO2S6IQ5nQ!tg$!#@Z/!#nS>!#>/O5MQ!#=U93O6S6JO7!#=R+x!#<sG!#<e'!#<Q&0O2f1O2Q2|!#;f3Ef0Q5Yp,1B!#;P$!#yp/!ugy6J!$+XF!#~m/r!y^$!#?s%6K!v1-6K!v1Rf1!$+e%!#}p$!$+R$tO2S6L!v;8!v`$!z]'M!vG:O4S6N!y>$BQ6H!s/$@Q6A!v^y2\Q!y+1c!y+S2k!x}%m!uh:fZfYO2fZfP!u]1S6O!#w<H!#GgU2b!#Gg06!#F1Jb!yD4UO1O3S6Q!sq+R!v?CQ!#qI+Q!#Ex$6S!$8N$Q1WO!$2\/f0fZf5!$$`14!xa$GQ2@!s/$CQ6F!xjz!#I4D2!xI$!#JD-6TQ!#3Md2!$<1$6U!#3P>24!#6b+fH!#3S~!#3SNX!v8'3!$9,'S6V!v//!#4=Q9!#4=,!#4,UIf0!tZ$S6W!#40&6EO2!vp92!vp=O4Q1cO4S6X!#A&'!$Lr'2@KS6YQ4Vf[!#A+96?!#A+<!#Jt$WfYO3S6ZQ6Z!#A8,6[Q52O2S6\!#l$$6\!#6J'!#<k,6YQ6[Q5!u\$]!sO&]!|[$!sO86!yr$^!sO&^!v-$O2!#@k%O2S6_eQ6_eg02AUQ6[Q3qQ65g02BdS6`Q1AO2S6aQ68Q!s4$Q52Q1t!#@%%!s=/3Q1W!s=560Q6E!#@@%aO1S6b!#uB%6cO2S6deS6eQ6dQ5n!{u,1J!vP7Yf[O3S6fQ6fQ1}Q1Ff0O6S6g!uN&gQ1CQ1MO1S6hO2O2i2F1x!xY$FS6i!t$$!t-;!sz,!#OB$!t#%j!t#&j!$@5+!sr$k!srJG!sm%l!sm&l!sm2m!smI4d!sm%n!sm&nQ!uU%!sm'o!#B,%pO2S6qO!$;1$2CCS6r!su,f0!#O6%F!t@/g02DaS6s!sN1S6t!t9&t!t90eQ6ieQ5nQ6kQ6q!t5%F9Q6f!t'9Q33!sB&S6u!sw&u!uy0eS6vQ6k!sz%mQ6pQ6vQ6m!s6%o!#;O%6rQ1}!t0:6s!sB&S6w!t0&w!u%3oe!#L'%!}|+!uv0GWS6xQ4Vf]Q!#ez;Z!#GD-y!~6=!wy'!~&+z!zb%3S6{!tm&{!tm0!xo36xQ6z!zB-3S6|!s_&|!vX0!s_:G!sZ%}!sZ&}!sZF!yt$3S6~!sZ&~!to1!#3%&O2S70eQ70eg02HbQ4Vf\!vO=Y!#jL,!#5\AXfZO3S71Q71!vX,!#3I21FQ6h!s=6!#Z#%1Q!sB6G!s=84d!sp%!#43&O3O2S72eS73Q72Q5ng02J1S74Q1Bf\Q6zQ68g02K?S75Q10g02LK!#fL&DO3S76Q3wO4S77O4S78Q1HQ!sb0Q!s]$Q76Q2gO4S79O4S7:!}h%7;!#][36y!#][&7<!ws'K!wv$!#vf1[!zQ-7=!s[+>!$>q$!#p~$S7?!#\r$S7@Q5n!xe&7<O2S7A!s{&7<!sX,S7B!#gv2!#f@O!#ekD!#dWK`Q2XQ!$K?'S7C!#dOJ!#>N0AQ5RQ!#c}%JQ5WO2S7D!#cQC5Yf\p,1Bf7!#cE5S7E!#k;7Q5@Q!#k1&MWS7F!s1%N!$;F$DO2S7GQ5EO3Q5IO3S7HQ!#jK0!w-p!#Rj:OQ!#OD/!#j'@O!wJ$!#Bw'<!#P1+7I!wU^1Hf3Q6LO2Q1IQ5X!z8&J!w\D6M!w\@KO4!{6'JO2S7LQ5`Q7<O1S7M!$/8-!#e+$6zQ55O2S7N!sU&OO!$oF&7N!|R1Peg02NiS7QQ6zQ76O2S7ReQ10p-0g02P4S7S!~D'7O3g02PQS7T!~b'g02Q[S7U!sI-S7VO4Q!sv&VO2!#{S,101S7WeQ78eQ5nQ7:Q2@!#3'%!~o+7?Q1HQ2!$$S$0g02R8S7XQ1Bf]!$I]%g02S8Q29Q1D!#fo%S7YO4Q2gO3O!#{#&;S7Z!#[j%7AQ7BO2S7[!t$/Q!s{%\Q1\!vg$!#g[$2gO3S7\O2S7]!$Cg/!{l1Q5B!s+$C!#s4%4dO2S7^O3!sE'EQ5HO3S7_O3!{p%!sf2!|O$Q7GQ7^O3S7`!|E&a!|E2S7b!|J~!|J/M!|J2!sM97CQ7IO7O8S7!#V6H8!|$/Q5S!|%&HQ7DQ7JO!#q/;f0!{u14!{u/Q5nQ2?Q7\Q1c!yX$!#Ov2!$m@$!$HPH!#73%:!$GmAQ2?f0!tS%i2G7!$ev%!s7$GS7dg02SXS7e!yi%7<Q1GQ7EQ7K!tq%g02Tmg02UXS7f!#=o+G!}M&!$+g&DO2S7gg02V2S7h!#=j%7fQ3G!#s]$VW!sb,!sZ&!$X]$!$'D,GQ1D!s<'!sv$iO<!v@bW!v@I7g!v@'!wu&GS7jQ1=!#4L%7>g02W9S7kQ1<f0O2S7!#JY%7lQ1]Q7>Q!$[R&S7mfWf1g02Wc!#52&!#>]-\!#>]-n!#>]'oQ!t&%!s=$pO2S7q!t,$p!t,$o!t,$S7rO2S7s!zD&!sG1!$Kp$O2S7tg02XJQ7qQ7s!sL4Af0!#H|&DO1S7uO2S7vO2g02Y3!sZ$qQ2fp-0Q7qO2Q1Y!s1%Q7qO3eO3Q7h!{|&1L!ss0L!s=%g02YYQ1Lf1f0O2O1i2H1y!sJ$H!sP&7pQ7p!xS&7pO2Q7rQ7vg02Z7!t$'!s%/]!t40!s19]!sS&!s{$g02Z]!t[+[@Q1]!t[&4O2i2I1m!s]$Ii2J1n!s1$JQ7oQ7o!tb'o!um$!s1%Q7oO3eQ3HQ7ug02[d!#FA&!#6V$G!{D$!tc86`!sv&3G!$Bf$!sI'!{J$7iO<OBO<O6f0O4S7wQ7tQ2<Q2>Q2BQ2CQ!$|/$27O2S7xQ!${|'27!z4%1JQ28!#400S7y!${?%!${g$27!${g+!tJ$1S7z!${a/!sh0!sF${!tF&!z`-|!tK,!}_-!tP$35!tP3}!tP0!sV&!tU5~!tU0!sm0121S80!tU'VO2S81!tP-V!tK+!#b|/000S82!tK1V!tF483!$~X0W!tF34!tF&6DO2S85!tF,6D!tF+!#]F/!tF$6!tF06D!tF57!tF0!#^011S88!#Bd+!yo&!#<_1^!#<h25GO3!#=<$89!#=<9!#=s%eO2S8:!s:'F!s[$!sX'!#=A'!#=>-HQ1AQ2Jf!s1+!#6m$f3!$uo%4!|X$4S8;!#fHv!$\62!$p@$!$ZL$SO2S8<!$pK$8=Q!$oj%8>Q2X!$}L+!#8]A]Q2d!t3&8>!$]:$!#cT%7S8?!#?gC!t&?8=!#l608@!#@^Z!#uk86O6!tOB<!%&W,!%A9%2S8A!t_+B!#A[D2^!v_M!$k_-8AO3!vj0CO8!$5PLK4__x!$iw$Ki2L4__x4!s4$L!s+$E!|-3!#<E&f0Q5VO2S8Df!#4E$f1Q1]Q8D!#;T+8E!#7s%29f!$>#,S8F!#oU$8GQ1Hf6Q1If5f4O2S8H!#<M$1If3f4!s|%4Q1]f3Q1^!s{'I!#D&1!#D01!s+$K!s+$L!#M<'!#Ac+fhO2fhfg!#>1%=O2S8Jp,1Bf;fCf^O8!#C2&M7__sat2!$j?$Mi2N!s7&!#q;$Ni2O!s7&!#j=$Oi2P!s7&!w4%Pi2Q!s7&!w?%Qi2R!s7&6!s7$Ri2S!s7&7!s7$Si2T!s7&!tV%Ti2U!s7&!#FB$Ui2V!s7%3!#Aj$Vi2W3Hx!s3%WO2i2X2Hx!x%$X!#;=$O8O4O4Q7LQ!#OY&7P!#L?;OO1Q!#M'/S8KeQ!#Nv+Q76O4S8L!#OP%Q!#OK+9O3!sN0U!s?-S8M!#OA'8M!#OA38NeQ7:!#bo&g02\I!sn+3qQ65!sq%O2S8OQ77Q3qQ8OQ79Q2EQ8O!$'t%8PO4S8QeS8RQ8Qg02]XS8Sp,2fxQ1Bg02^jS8TQ4oQ3qQ10Q3w!s/,2EQ10!sn'U!s>$?Q66O1g02`DQ5:O!$JQ$!s;%O1O3S8VQ6:Q6cQ8Pf^!#`{37=!#`o%S8WQ4Z!#`p6Zf\O3S8XQ8XQ1}O4S8YQ4^Q4F!$QV%4F!%O7&<Q4FO2dO3S8Zf]Q3^g02aOS8[Q56Q4HO1S8\!vF$6Q4c!#I\$!s4,!$E8%1S8]!s<-GO1S8^!s7,4dO1S8_!s7-eO1S8`!s7-fO1S8a!s7-gO1S8b!s7-hO1S8c!s7-iO1S8d!s7-jO1S8e!s7&6!tu-4lO1S8f!s7&54!s/'5!s/%g02b^Q4bg02clQ5:g02e:Q41g02fHQ27g02gVQ5:Q6!$Jf$8gO2O2Q56!$Ra'1O2Q8gO2S8h!t&2!tM$q!vR/4r!s40s!s40t!s4+58!s=-v!sK0w!s40x!s40y!s40z!s40{!s40|!s40}!s40~!s4/50!s401!zl%!zi$3!s$ES8i!sEAj!$72$hdS8kg02j0!$N6'Q8h!#tp$8k!{{%lQ1EQ60O1S8m!t`$!#uu1!%\5C!s%~!s%7P!$[22!s$1S8n!sGA!s$ES8oO1!#xc8CQ!t,$!#xh6!#l%7!%H{$3Q!sx$1S8p!#li<!sB8G!s=84d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!zp&!#t,,!s$`S8qQ3qQ75Q76!s/,2EQ75!#4V$rO3S8sQ2E!#?C%75O2O1S8tQ8r!tk$5!s%'6Q1AO2S8uQ6`O2S8vQ66O2S8wQ68Q!s4$!s/$uQ6`!uF$6!uF$5Q1JO4!#gA$5:!#5z%w!tJ%xO9S8yQ5kQ2f!$+~$k<S8zQ2G!$ML$2S8{!sz$!s9+Q!sU$O4S8|!#Xn$8{g02lKS8}Q1BQ!#@d$2gQ8UQ8Vg02mRS8~Q4F!#@0$g02ndQ1AQ8WO2S90Q8PO5S91Q!$Ne&8Q8|O3dQ2hg02oDS92Q17f0O1Q17!$U%$!$IB$7f2O1f1f0!$R>'7kf3f2O2!s/%!$Q>$9!$f|%!sI,!$CM$!s/$0O2!sc&7f3O1!sA$!sV&S94Q9!sB'4O1!t$$!sB&g02obf2!tJ%f0n20!#Do&12!s-%0i2Y2b!#[/$Yi2Z2b!$Zk$Z!s+$JS95Q!uM494pB112Y!s+$Z!s+$JS96f0Q1<Q4GQ1\Q4FO1S97!#\=%4F!#]5+k!sK%!uO$Q1<Q97O2O3d!#cH%<S98f4f3!u&&L!%,h030FS99Q4Vf_!#~k97n!#~_B[f]O3S9:Q9:!$&9,9;g031QS9<Q8yO1S9=!wt%HQ!%&]&Q!%&X$32[S9>g033iS9?Q6:g0357S9@O2S9AQ9=O2O2Q3wO3S9B!$O0%!$lQ$a!xV'C!#N:,A!uN%6@S9DQ1Bf^Q9;Q8yO4!$rT1_Q8Zf^Q3^O5S9E!$qR-\Q5ZQ!u5$7JS9F!u5&GO2O1g038RS9HQ9;f^g039_S9I!sG&J!$xZ'O!$m{/!$t$/!w2%`!$&w<]!$&wL\f^O3S9KQ9!$[N-9LQ!w10!vR2b!vR'M!vR2Q!vM%_Q9L!vM7`Q4Gf_!vM&N!vM5LQ!v@%Q9HQ9Lf_Q!v-:!$w-=aQ4Gf`!t1&O!t1-4IQ3df`!$u23^!#Tw,9P!$u2J]f_O3Q9PO2S9Q!$u//9Q!$u/19R!$u/M9R!tM$3S9S!$u/F9P!t|%S9T!$u/49PO1S9U!$u/7c!$u/59V!t~%W!z5,f0!z10b!z1=_!z1M^f`O3S9XQ9X!z1/Y!z1@d!z1'Z!z19aQ9Y!z17bQ4Gfa!x~&[!z15Y!z1/Yfa!z15!uu,c!uu=`!uuM_faO3S9\Q9\!uu/]Q9=f1!uu51Z!#:%$Q1Zfe!u{'^!u{9bQ9]!u{7cQ4Gfb!u{&!%3t+1!u{']!u{/]fb!u{3!|~>eQ4Gfd!t%&`!|~4d!|~4b!|~/a!|~KafcO3S9bQ9aO2S9c!}%1c!}%3d!}%Od!}%'e!}%Ha!}%'f!}%6aO1S9g!}%8g!}%7h!t~%i!}%0!z+%e!z+:9a!yx=9bQ9b!yl/jQ9=f3!yl86!yl'h!yl'k!yl9eQ4Vff!{b=c!{bMbfdO3S9lQ9l!tt/m!zs7fQ4Gf!wY%S9n!s=+4!zs'm!zs/mfe!zs4!ui57!ui'i!ui'o!ui9fQ4Vfg!ui=d!uiMcfeO3S9pQ9p!ui/q!ui7gQ4Gff!ui&r!s=+5!ui'q!ui/qff!ui1!}\>iQ4Gfh!t#&s!}\4h!}\4f!}\/t!}\KefgO3Q9tO2S9u!}Y1u!}Y3v!}YOv!}Y'w!}YHt!}Y'x!}Y6tO1S9y!}Y8kf!uf$z!}\3{!u%%|!}\0!yr29!yr$9zO3S9}!yl9iQ4Vfj!yl=g!ylMffhO3S9~Q9~!yl-:0!yl7jQ4Gfi!xk%:1!s=+8!yl&:0!yl-:0fi!yl2!u5+jQ4Vfk!u5=h!u5MgfiO3S:2Q:2!u5/3!u57kQ4Gfj!u5&4!s=+9!u5'3!u5/3fj!u5/!{y>mQ4Gfl!s}&5!{y4l!{y4j!{y-:6!{yKifkO3S:7Q:6O2S:8!{|0:8!{|2:9!{|N:9!{|&::!{|G:!%Ie$1S:;!{|5:6O1S:<!{|8o!#:W5:=!t~%>!#:W0!y>$lQ4Vfm!y>::6!y2=:7Q:7!x~/?!x~7nQ4Gfm!x#&@!s=+<Q!$yY'n!zb=k!zbMjflO3S:AQ:A!tb/B!z,/Bfm!z,1!tx0oQ4Gfn!tx&C!s=+=Q1\!#oN$:DQ3df!%H6$!$Nx1l!z+/E!$~a'J!z1=!u96kfmO3S:FQ:F!%,h-:EO6S:G!zI1G!zI3H!zIOH!zI'I!v%&S:J!$4-'!v4%!ux3!wr%o!y>;E!y>>!uG&!wZ+KQ8\!wZ+KfnQ8!x%$L!w]9pQ4Gfo!w]&M!s=+>Q!wU%o!wU7m!wU/N!$;p&:O!$J6$:P!w[NlfnO3S:QQ:Q!w[0NO6S:R!w[1R!w[3S!w[OS!sZ%TO3S:!%Ri$!}|'ef0O1Q:J!%WT%:P!t}$!vD0qQ4Gfp!vD&V!s=+?!vD&p!$Jc%!umLmfoO3S:WQ:W!%541n!vz,O6S:X!uy1X!uy3Y!uyOY!zV'Z!uv+012;f0Q:OQ5`Q:OO1S:[O6!zc'!x~::OO1Q!vh%\!yl'95Q!#_D'IQ:!$D\&4H!#_<2I!#_<':D!#_</!#>|&!#{g$H!#{g,HO2dO3Q:D!%q{%=Q:DQ1=!wj2sQ4Gfr!wj&]!s=+Af0Q3dfr!#:a3p!{+/^!#:a'S:_!x5LofqO3S:`Q:`!z|0^O6S:a!x%1a!x%3b!x%Ob!x%%!uT&cO3i2[1b!x-$[S:df1Q4If0!x$+!us'rQ4Gfq!s\&e!s=+@!#=n%q!v34o!v3/f!#=nA!v06nfpO3S:gQ:g!v00fO6S:h!v01h!v03i!v0Oi!{3'!#AD$O3g03:hS:k!#@r:tQ4Gfs!v&&l!#@r3s!v&4q!v&/m!y7-n!#@uApfrO3Q:mO2S:o!uj1o!uj3p!ujOp!uj'q!#@rGm!t1%rO1S:s!#@u5mO1S:t!#@u7v!#@u6u!sv%v!#@u&fAQ5n!#32&!}$-!vp&rQ!|Y;33Q:`Q:^O2S:w!v?1w!v?3x!v?Ox!v?'y!v?41ZfA!%>v$:z!vI5^!xJ'{O3S:|!s]3!x9$}!vS$^O1S:~O3S;0!vV01ZfC!#SX&u!v\6;1O2S;2O2S;3f0Q5nQ:|Q;2g03;BS;4!t:+!%?%$3h!&ZP+3h!$2?$;5Q3oeS;6O2S;7!#>t+s!#>t:^!#>t=!#4b%!#>t&;8g03;`S;9Q8jQ;!#GD%Q:_f=Q;6O1S;:Q2fQ1=Q:_O2S;;!&$z';7Q:_!#7?+n!u?$YQ1=!#b5$!w,029fr!|c-;<!t5%!#:#%[S;=g03<!&@|$=!sd$!sg/:m!%xD&:r!$W3&=!w&%Q1\!&-mo!&7Q,!%{v&3=Q3<!$WTA!u=$!&7<>2l!u9'3AO!%{V2sp!%{V3O8S;>Q1ZfB!zy%;?!&58$\1A!sG$\Q5nQ;0Q;1Q!yY5l!yY-l!yY&@!yY%AO2S;B!yY&;8Q!xe&A!xe'~f=Q;AO1S;C!xe'~O2S;D!xe,BQ:~!xe,t!xe2;<!xE/E!sk'tO2S;F!uG&mO2S;Gf0O!$A#$\!|]%f;f1g03=Gf1Q3vQ3vQ2hf0O5O2i2]2Hr!sz$]!s+$AS;HO4O4S;IO4O4i2^3Hms!ss$^!#?:$!s2%i2_4__rc!s4$_!sa$^i2`4Hinv!s4$`!$W/$n211100001012!#3i%!sF$<i2a3Hf!tJ%a!sSEb2H!%xW$b!sRC!#6G%!sL&0!sL-12F000i2c1e!u-$ci2d4Hsok!s4$di2e3Hfb!s3$ei2f3Hv!s3%fi2g5Hpin!v#%gi2h4Hsc!$D2$hi2i3Hs!v$%ii2j2K!&Gk$j!$iz$3>XS;JQ4RO1S;K!%P~,!%_@%Q!%^s-2gQ!%^n2;L!$#_'3S;MO3S;N!$rY'!$JK+7b!$hMLg03?1S;O!$NP8LO6S;P!$O6Y!$c#E!&R<+;QQ5OO7S;R!$j+\!$PO95O6S;SO7S;T!t&+!%]6$!$s8Ni2k4__p!#=2$k!w605!vd$US;U!#6,$S;VQ!$Ni%!#73$f2O2S;Wf3O2S;X!sB'Df2O2f5O2S;Y!s7$!%]]&3Q1XQ8F!#O`&;Z!#5+%!#;7'!s+/!$tE1!s+$kf0Q5YQ1IfWfVO2!%]Q&fM!$k_$!$L_$!$k_'[eQ!%\{2;MQ!%X^-!z6,f0Q;JQ5cO1!%X@/;LO4eQ!%X3&Q!%X-6;NO3O4S;[eS;\Q;[Q!%X%$!%Wt';LQ5jO3S;]!%WV2;]O4S;^eS;_Q;^Q!%Oq'6>Q6IQ!%Gm7!%EM&!${X:Q5EQ5I!$[V3!$[T2!$[O/2Q2JO4f!$kO'O4!$[OB!|d:6PO6!${u\!%@KF!#;[$jO2S;!$Z5&!$XQ-!$['U;`Q2dQ!%GH+;a!su+6R!|YS!w\,6SQ!|C'!$|t$1If1!&{X&Lf3Q1!%A#$Q5U!$d$3!{h;!$Vq0ZO2fYfZf5fPfV!#;Q%!%AD+!%A?%!%>k%Q6deS;bQ6dQ!%0J&Q78Q!%/;'7<Q!%-5$7AQ!%,o,!#6wXQ!#6VD!#5bD!#5$,7C!wMT!#4x4;VQ;XQ!#4=%JQ;Z!#3{W\f[O2!$xZ&fR!#3{5S;c!}W3!}Z57`Q7H!}ZTIQ1Af3O2!}a1S;d!wVe!}K:;Q!$arDXQ!}@-S;e!xGDa!t[[S!$~S0!%/?$!y/PK!}\3!y/%1HQ;WQ1If2!v}$2S;f!$aZ%WO2S;g!$b-%!}l$tO2S;hO!&v_']f4!#UL%5!#Kg+!#:~'i!%7W,;j!z/8!z57K!~N+6Mf[!z-,fX!z0%8!z01k!$_o,7PeQ7ReQ!%-W<!%,`$7[Q!%,&1!ze6!$n[&8:O3Q7a!%+lB!$n_%gO2O3Q!%,C+!$nS6!zsg!z&P7c!yBS!y90;fQ!xv$!#@m%3O2Q!xt%!%4Y&;iO2Q;j!#3\9!xS8f0!xJ7!#@Q1!%,2&7dQ!%'V0;cQ;kQ!%$a$!%$/$Q!$yk47xQ7yQ7zQ7{Q7|Q7}Q7~Q80Q81Q82Q83Q84Q85Q86Q87Q8!#Q1'!x{7!xK&fO2!#4s+!$t%-!sU28:Q!$tw+!xp7!$stD!$qtD!#?m98@!#?m[!#IPE8!#T{'!$q5/8C!#4;WL!w:08EQ8G!#>w-!#>/-5O2Q8HO2Q!$nkNf0fhfgQ!$nL/!yy/M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!$@1&!$m%88KeQ8LeQ!$kN0Q8QeS;lQ8QQ!$jf+Q!$ja72g!$ja/;mQ!$j=0!$i{$!$iW'!$i=%Q!$i8%FO1S;nQ8jQ8lQ8mQ8qQ8sQ!$T:$8xO9S;oQ;]Q2fQ!$Rw3!s@$O4S;p!#nB$8{Q!$Rr1!tZ%!$RL/;p!$RL$Q!$Nb<Q99Q9;Q9<Q;oO1S;q!$M]7Q9>Q9AQ;q!#[5$wO3S;rQ!$M/3Q!$M&,;o!#}v'!$Ln7Q9F!tA&s!#x/&9;f^Q9I!s=&tO!$L_H9LQ!u+0;rQ!$KD?!tg/!$K07!t_-Lf_Q!tW:!$,W5!$Jt0GQ!$Hx+!$G`:9Y!u25!$FE>!u2/!$F17!u2-Yfa!u25!tF']Q;q!$E&,;rQ!$Dh?!tF/!$DT7!tF-]fb!tF3!vJ7`!vJ2!$BA'!$A%49jQ;q!$@:,;rQ!$?x<9m!t|0!$>]7!t|-mfe!t|4!t4,!$>C;9q!t40!$=$7!t4-qff!t41!v07s!v02!$:p'!$9U4;rQ!$9A<:0!tj/!$7~8!tj,:0fi!tj2!$7~,:3!sr0!$6c7!sr-3fj!sr/!u\6!$6O0GQ!$4P+!$389:?!tP0!$254:B!tP/Bfm!tP1!s]%!$,x-97Q!$-K+;u!$-KD:KQ;n!#gr$!$,O1!$#;/97Q!$&k7;u!$&k5!$&W/97Q!$$U7!$$M:97Q!$$;,8!#i<%8ZQ97!#i<'97Q!#|9$G!#|9,!#{}0GQ!#yf'Q!#ya4!#yM0GQ!#wN+!#v3FGQ!#te+;3f0Q!#iM$pB!#iF2!s+$!#i>%!s+$`!#h5Ga!sLH!#i%c!tl$!#h0$d!s+$!#i6$!'4x$g!s+$!'2r$ii2l3Kn!#hO$lf0O1n10212[12A01021112c1112J!sU$[!s+$A!$?l=UQ3]Q2gO1fT!vf$!wS-10Q1=Q4BQ3b!sH$!sP'!&Sw4T!#s{04A!$@'JQfSO3Q4AO2S;v!#zs/;v!#zs1;w!#zsM;w!tM$3S;x!y4'!#~4>4!#q{%S;y!#~144AO1S;z!#~17W!#zS6{!#?/0e!s/$C!s+$D!#{?+RQ1[Q3w!t}$!&[z5!s@'=O3Q4>Q4@Q!&Zs'!&ZeT!'Uk04DO1S;|!$|G3;}!&YL$;~!&ZIO!s%+2Q!s{6<0!s{%<1Q;~!wv2!&XJ84P!wJ24OO3Q!&W[54RQ5gQ5fQ5mQ5lQ!&@<'5qQ!&?i05oQ5rO3S<2Q!&>F+!s3$f6Q!&>%3qQ!&=&1oQ5~O3Q!&;b%<3eQ<3eQ!&;]+!&;+3!&;C6h!&;C$!&:a%<4O3S<5eS<6Q<5Q!%yO$!#b}$8R!#J?78UQ8VQ<4!#Iy7;}!w_&!x1$!$7i%;}!#z^$<7!#J;-<0O1S<!%08,!%4M,!%4@'!%48'!%40'!%4$'!%3x'!%3p'!%3h'!%3`'!%3X4!%3P+!%2C&54Q!%/MA<9!#L,:<:!$x;%!#L,3!s@$O4S<;!#L,:!vf%8~Q;}!vl&!$wg&<<!#LA,<;!#LA&!$<R+;~Q1\Q;}O1S<=!$&'%;}!$<Z1;~!$<Z'<=!$<Z/S<>!#M4D<:O1S<?!#M4<?Q<4Q9@O2S<@Q<?O!#M?'<A!#M?@<:!$L73_Q<7!$sC&<B!~L/!#MS,!t`%C!#MS2!s=%D!#MSL!uK0<A!#MS@!t{6`Q;~!$qq&<!#OP5LQ!ts-Lf_Q!tk:!$qq?;~!$qq&<F!t1-<1Q!$ou89U!#4Z19TO3Q!$o-%<G!#NL;!v'4!#NL>!v'6bQ;~!$mk&<H!v'5Y!v'/Yfa!v'5!tZ']Q<?!#N`,<A!#N`@!tZ6cQ;~!$lJ&<I!s=+!#Nt,!tZ-]fb!tZ3!$lJ?;~!$lJ&<J!wW2!$jK79g!wW3fO3Q!$i\%<K!#OY5<?!#OY,<A!#OY@!uu6fQ;~!$gL&<L!s=+!#Om,!uu-mfe!uu4!tH,!#Om>!tH6gQ;~!$f'&<!#I-+!#P%,!tH-qff!tH1!$f'?;~!$f'&<N!w=2!$d/79!#An29xO3Q!$c=%<O!#Pf2<A!#Pf@!uc6jQ;~!$az&<P!s=+!#Pz,!uc,:0fi!uc2!#Pz0!t-6kQ;~!$`s&<Q!s=+!#Q6,!t--3fj!t-/!$`s?;~!$`s&<R!vi1!$^t8:<!vi2:;O3Q!$^,%<S!#Qs:!uI6nQ;~!$]>&<T!s=+!#R/,!uI-Bfm!uI1!sq0oQ;~!$\7&<U!s=+=Q1\!#?8%V!#RK,<W!#RK1!sY3!#RK$<8!#RK7!sP'pQ;~!$Xt&<X!s=+>Q<V!#R_8<W!$VL?;~!$VL&<Y!s=+?!st$!#RsA!tL4!$T06<1Q<V!#>T%<0!#>T1<1!#>T+V!$T0<<0!#CE+<0!$T0$<V!#Sr'<V!y%$!uN0sQ;~!$T0&<ZQ:c!$>@'<[f1Q<1!$QX7;~!$QX&<\!s=+@!zS$!#TY=!sO'tQ;~!$O<&<]!{;2!$M=7:t!{;3sO3Q!$LK%<^!#U>6<Z!t#+A!t#$!$J}4:zQ:~O3S<_!s:-}Q:{O3S<`Q;1O2S<aO2S<b!$It$<_Q<a!$C<%!$ID'!$Bi$<9!$HP,~Q;:Q!$BW-7!$BW1;EQ;FQ!$DH$!x6$\!t,$`!$DC+!$Cp1<9!$Cp,_Q;CQ!$IE-B!$IE1;=Q;>Q!$C-/!$BT%<c!#X,~!#X,~!#X,H!sp$j!#]f$KQ!$8b$!$80$!#M@$!$1?-!#pY9!#n_$!#M@<!#L~0!#IE$dQ!#K4=e!#p;:!s@$O4S<f!#p;@!#Jx0f!#Jx%!#J,GeO1S<g!#J,;<@Q<g!#Iz,h!#IzAe!#8s'!#If<!tA$i!#If3!s=$j!#IfM!u+/<h!#IfA!tg-!#IR8i!#IR0j!#IRJ!#I>/;~!#I>,!#Hm>!u23!#Hm?!u2-!#HY8i!#HY0j!#HY<g!#HY-h!#HYA!tF-!#HE8i!#HE0j!#HEB!#H1/;~!#H1,!#G`8g!#G`-h!#G`A!t|-!#GL8i!#GL0j!#GL7h!#GLA!t4-!#G88i!#G80j!#G8@!#F|/;~!#F|,!#FS5h!#FSA!tj-!#F?8i!#F?0j!#F?=!sr-!#F'8i!#F'0j!#F'>!#Eo/;~!#Eo,!#EF=!tP-!#E28i!#E20j!#E22!#DC/<=!#Dn-k!#DnHd!#Dn7!#C40=!#DZ9k!#DZ5!#DF0=!#DFQ=!#DF,<>!#=q%<7Q<=!#CG+=Q<[f1Q;~!#Bt,!#B`/;~!#B`?!#BL/;~!#BL,!#A{E;~!#A{,<bf0Q!#?4~!#?4~!#?4O!#p4k3w!#p4B3w!#p4$3w!#p43!#nG8;z!#G>1;yO3Q!#mX?n0112[01!%wQ$f4f2O2i2m3Hg!$]<$mQ3}f6O6Q3fQ3}O1g03@2Q3}!$@?%!'ow'gf9O!'`V0!&qJ^!&ju9TQ6VO7S<l!$8:'<l!&pTGHQ6UQ!&iO$HQ!&mN$1O2Q1If1!&kG$!&2T-7f0!&iU,>O!'rF4!%&+-fN!$g6'YO2!#H1'!{a%C!s2-D!s2%i2n3Hr!z$%ni2o2HF!s2$o!w5'!yL<JQ3]fKO1fI!yK93`Q2qQ!'Tf&K!yR$fK!#v_6IQ!%+A1fG!u;/!#vf+fQ2rO1O!'bJ;;5O!'PW$0Q1AfK!$mA1qO2O2S<mQ2q!'b'C;@!sp12qQ<m!'Sf8!#F2,!'`u$;@!s/'5Q!'a/-3s!$j],s!#R^$!sF0t!sF-t!sF&!'aK'!#G+%!|['yQ1ZfL!#wG4!|j2i2p4Lil!#3\$pi2q4Lai!s4%qi2r4Ln!s4&ri2s3Lh!$fa$si2t3Lw!s3%ti2u3LI!$>H$ui2v5Lstrm!s5$vi2w3LH!yb%wi2x3LP!$>A$xi2y2LW!s2$yi2z2L!$>k$zi2{3Ls!+1e${i2|2Hk!t|$|i2}3H2!#5|$}i2~3H1!s3%~!#3#-i304HmappB0130i312Hn!s2$1i322Hg!s2$2i332Hc!s2$!#:}$Ji341!t7$34i351!sN%!'~b$Ii364regs!s:$!}^%@o").
Qed.

(* [comment removed for export] *)
Lemma hl_loop : forall (hd : bool) cnt regs m (g : Z -> Z) k n,
  k = Z.of_nat cnt -> 1 <= k <= n -> n < 2 ^ 31 ->
  cells s6u_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) ->
  mapped m B (2 * n) ->
  getr regs (hlRP hd) = zw (B + 2 * k) -> getr regs (hlRN hd) = zw k -> getr regs 10 = zw ws -> getr regs 20 = zw 3 ->
  exists R m', msteps s6u_segs (mkst regs (hlPC hd) m s6u_rom) (mkst R (hlPCX hd) m' s6u_rom)
    /\ cells s6u_segs m' B 2 2 n (fun i => if i <? k then shv (g i) else g i)
    /\ agree_out [(B, 2 * n)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HB HFW.
  intros hd. induction cnt as [|cnt IH]; intros regs m g k n Hk Hkr Hn Hc Hg Hmap HP HN H10 H20; [lia|]. open_fw.
  destruct (hl_step hd regs m g k n Hc Hg Hn Hmap HP HN H10 H20 Hkr) as (R1 & Hms1 & A13 & A12 & Hfr1).
  pose proof (shv_range (g (k - 1)) (Hg (k - 1) ltac:(lia))) as Hsr.
  assert (Hc1 : cells s6u_segs (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))) B 2 2 n
                  (fun i => if i =? k - 1 then shv (g (k - 1)) else g i)).
  { replace (B + k * 2 + -2) with (B + 2 * (k - 1)) by lia. apply cells_write_cell; try lia. exact Hc. }
  assert (Hg1 : forall i, 0 <= i < n -> 0 <= (fun i => if i =? k - 1 then shv (g (k - 1)) else g i) i < 65536).
  { intros i Hi. cbn beta. destruct (i =? k - 1); [lia | apply Hg; lia]. }
  assert (Hag1 : agree_out [(B, 2 * n)] m (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1)))))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; cbn; lia. }
  destruct (Z.eqb_spec (k - 1) 0) as [Kz|Knz].
  - exists R1, (wbytes m (zw (B + k * 2 + -2)) (Z_to_le_bytes 2 (shv (g (k - 1))))).
    split; [exact Hms1|]. split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc1). intros i Hi. cbn beta.
      destruct (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia;
      replace i with (k - 1) by lia; reflexivity. }
    split; [exact Hag1|]. split; [intros x Hx; apply wbytes_grows; exact Hx | exact Hfr1].
  - assert (HP1 : getr R1 (hlRP hd) = zw (B + 2 * (k - 1))) by (destruct hd; cbn [hlRP]; [exact A13 | exact A12]).
    assert (HN1 : getr R1 (hlRN hd) = zw (k - 1)) by (destruct hd; cbn [hlRN]; [exact A12 | exact A13]).
    destruct (IH R1 _ _ (k - 1) n ltac:(lia) ltac:(lia) Hn Hc1 Hg1
                 ltac:(apply mapped_wbytes; exact Hmap)
                 HP1 HN1
                 ltac:(rewrite (Hfr1 10%bv eq_refl); exact H10)
                 ltac:(rewrite (Hfr1 20%bv eq_refl); exact H20))
      as (R2 & m' & Hms2 & Hc2 & Hag2 & Hgr2 & Hfr2).
    exists R2, m'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc2). intros i Hi. cbn beta.
      destruct (Z.ltb_spec i (k - 1)), (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia. }
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag2]|].
    split; [intros x Hx; apply Hgr2; apply wbytes_grows; exact Hx|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End SlideLoop.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition LREGS (regs : bvmap 5 word) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw (sp - 96) /\ getr regs 18 = zw (S + 5932) /\ getr regs 19 = zw ws
  /\ getr regs 20 = zw 3 /\ getr regs 21 = zw 32 /\ getr regs 22 = zw 2 /\ getr regs 23 = zw 261
  /\ getr regs 24 = zw (ws + -262) /\ getr regs 25 = zw 1.
(* 1.4 UBSan: s7 = 261, s8 = w_size - 262, s9 = 1 (1.3.1: s7 = w_size - 262, s8 = 261, no s9) *)

Lemma LREGS_via : forall regs R (l : list reg),
  LREGS regs -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [8; 2; 18; 19; 20; 21; 22; 23; 24; 25]%bv = true ->
  LREGS R.
Proof using .
  intros regs R l (A8 & A2 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X18 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & _).
  unfold LREGS. rewrite !Hfr by assumption.
  split; [exact A8|]. split; [exact A2|]. split; [exact A18|]. split; [exact A19|].
  split; [exact A20|]. split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|exact A25].
Qed.

(* [comment removed for export] *)
Definition LP : list (Z * expr) :=
  [(8, EVar 32); (2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (19, EVar 39); (20, ELit 3);
   (21, ELit 32); (22, ELit 2); (23, ELit 261); (24, EAdd (EVar 39) (ELit (-262))); (25, ELit 1)].
Definition LB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537)].

(* [comment removed for export] *)
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25).

(* [comment removed for export] *)
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition moreof (s : deflate_state) : Z := 2 * ws - ds_strstart s - ds_lookahead s.

Lemma h_noslide : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_strstart s < ws + (ws - 262) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m s6u_rom)
    /\ LREGS R /\ getr R 9 = zw (moreof s) /\ getr R 11 = zw (ds_strstart s)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HW HK HL H10 Hns. open_fw. open_wf HW. open_lregs HL.
  destruct HRI as (Hz & _). trim.
  cellS Hz dsl_strstart C172. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_w_size C80. rewrite Vws in C80.
  run 30%nat [true] [RVal (EVar 42); RVal (EVar 39); RVal (EAdd (EVar 39) (EVar 39))]
      [(10, EVar 41)] [(41%nat, 65537); (42%nat, 65537)]
      [ds_lookahead s; ds_strstart s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (9%bv : reg) as A9. symex_reg HR (11%bv : reg) as A11.
  unfold moreof. rewrite szwrap32_small in A9 by lia.
  split; [rewrite A9; f_equal; lia|]. split; [exact A11|]. fr_weak Hfr.
Qed.

Lemma h_slide : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw (ds_lookahead s) ->
  ws + (ws - 262) <= ds_strstart s ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ LREGS R /\ getr R 1 = zw (addr! (AddrU.f_fill_window + 0xb8))
    /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart s + ds_lookahead s - ws)
    /\ getr R 9 = zw (moreof s)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HW HK HL H10 Hsl. open_fw. open_wf HW. open_lregs HL.
  destruct HRI as (Hz & _). trim.
  cellS Hz dsl_strstart C172. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_w_size C80. rewrite Vws in C80. cellS Hz dsl_window C96.
  run 30%nat [false; false; false] [RVal (EVar 42); RVal (EVar 39); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 34)]
      [(10, EVar 41)] [(41%nat, 65537); (42%nat, 65537)]
      [ds_lookahead s; ds_strstart s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (9%bv : reg) as A9.
  split; [exact A1|]. split; [exact A10|]. split; [exact A11|].
  unfold moreof. rewrite ?szwrap32_small in A12 by lia. rewrite ?szwrap32_small in A9 by lia.
  split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|].
  split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

Lemma ret_ok_zw : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof using . intros z Hz H2. apply ret_ok_even. rewrite u_zw_small by lia. exact H2. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma CSTL_set_window : forall s w', CSTL s -> arr_len w' = 2 * ws -> CSTL (set_window s w').
Proof using . intros s w' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.

Lemma slide_copy : forall regs m s n,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0xb8)) -> getr regs 10 = zw W -> getr regs 11 = zw (W + ws) -> getr regs 12 = zw n ->
  0 <= n <= ws ->
  let w' := arr_blit (ds_window s) 0 (ds_window s) ws n in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0xb8)) : word) m' s6u_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w') /\ LREGS R
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg MEMCPY PV2 ROM_local.
  intros regs m s n HRI HW HK HL H1 H10 H11 H12 Hn w'. open_fw. open_wf HW.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  set (bs := fbytes (arr_get (ds_window s)) ws (Z.to_nat n)).
  assert (Hrd : rdn s6u_segs m (zw (W + ws)) (Z.to_nat n) = Some bs).
  { subst bs. apply (cells_rdn s6u_segs m W (2 * ws)); try lia. exact Hwin. }
  assert (Hlen : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  destruct (MEMCPY m regs W (W + ws) (Z.to_nat n) bs (zw (addr! (AddrU.f_fill_window + 0xb8))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia])
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 H10 H11 ltac:(rewrite Z2Nat.id by lia; exact H12))
    as (R & Hms & A10 & Hfr).
  symex_pc_lit_in Hms.
  exists R, (wbytes m (zw W) bs). split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_blit; exact Kwl).
  split; [|split; [apply CSTL_set_window; [unfold CSTL; tauto | exact Hl']
         |split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity] | exact Hfr]]].
  eapply (RI_updW m _ s w' 0 n HRI ltac:(unfold CSTL; tauto)).
  - replace (W + 0) with W by lia. replace (n - 0) with (Z.of_nat (length bs)) by lia.
    apply memcpy_agree_out; lia.
  - intros x Hx. apply wbytes_grows. exact Hx.
  - lia. - lia. - lia.
  - exact Hl'.
  - pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window s)) 0 bs Hwin
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
    replace (W + 0) with W in Hc by lia.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
    rewrite arr_get_blit. unfold arr_inb. rewrite Kwl, Hlen.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i (0 + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (0 + Z.max 0 n)),
      (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth; [f_equal; lia | lia |].
    intros j Hj. apply (wf_wb _ _ _ HW). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition slide_fields (s1 : deflate_state) : deflate_state :=
  let s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws)) in
  let s3 := set_strstart s2 (ds_strstart s1 - ws) in
  let s4 := set_block_start s3 (ds_block_start s1 - ws) in
  if ds_strstart s1 - ws <? ds_insert s1 then set_insert s4 (ds_strstart s1 - ws) else s4.

(* [comment removed for export] *)
Local Ltac in_LF := unfold LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

Local Ltac ri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply RI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma RI_match_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) (set_match_start s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_match_start s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_strstart : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_strstart s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_lookahead : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_lookahead s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_block_start : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 v)) (set_block_start s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_block_start s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_ins_h : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_ins_h s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_insert : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5932)) (Z_to_le_bytes 4 v)) (set_insert s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_insert s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma RI_high_water : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_high_water s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
(* 1.4: slide_hash ends with the store of slid.
                     (the slid landing, p17): slid is the layout's cell 59 and the model's slide_hash ends with
   `set_slid .. 1`, so the store updates the model state. STATEMENT CHANGE: `set_slid s v` here, and hx's post *)
Lemma RI_slid : forall m s v, RI m s -> CSTL s ->
  RI (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof using HD2 HFW HLFimg PV2 ROM_local. ri_field (dsl_upd_slid s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.

(* [comment removed for export] *)
Local Ltac cstl := intros; unfold CSTL in *; dsred; assumption.
Lemma CSTL_match_start : forall s v, CSTL s -> CSTL (set_match_start s v). Proof using . cstl. Qed.
Lemma CSTL_strstart : forall s v, CSTL s -> CSTL (set_strstart s v). Proof using . cstl. Qed.
Lemma CSTL_lookahead : forall s v, CSTL s -> CSTL (set_lookahead s v). Proof using . cstl. Qed.
Lemma CSTL_block_start : forall s v, CSTL s -> CSTL (set_block_start s v). Proof using . cstl. Qed.
Lemma CSTL_ins_h : forall s v, CSTL s -> CSTL (set_ins_h s v). Proof using . cstl. Qed.
Lemma CSTL_insert : forall s v, CSTL s -> CSTL (set_insert s v). Proof using . cstl. Qed.
Lemma CSTL_slid : forall s v, CSTL s -> CSTL (set_slid s v). Proof using . intros s v H. exact H. Qed.
(* [comment removed for export] *)

Lemma CSTL_set_head : forall s h', CSTL s -> arr_len h' = hs -> CSTL (set_head s h').
Proof using . intros s h' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.
Lemma CSTL_set_prev : forall s pv', CSTL s -> arr_len pv' = ws -> CSTL (set_prev s pv').
Proof using . intros s pv' HK Hl. unfold CSTL in *. dsred. rewrite Hl. tauto. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sl2 : forall regs m s1,
  RI m s1 -> CSTL s1 -> LREGS regs -> BSI s1 ->
  0 <= ds_match_start s1 < 2 ^ 32 -> ws <= ds_strstart s1 <= 2 * ws -> 0 <= ds_insert s1 <= ds_strstart s1 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0xb8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x124)) : word) m' s6u_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ LREGS R
    /\ getr R 13 = zw (HD + 2 * hs) /\ getr R 12 = zw hs /\ getr R 10 = zw ws
    /\ getr R 11 = zw (ds_strstart s1 - ws)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB PV2 ROM_local.
  intros regs m s1 HRI HK HL HBS Hmsr Hstr Hins. open_fw. open_lregs HL. open_ub HUB.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_match_start C176. cellS Hz dsl_block_start C152. cellS Hz dsl_strstart C172.
  cellS Hz dsl_insert C5932. cellS Hz dsl_hash_size C132. cellS Hz dsl_head C120. cellS Hz dsl_w_size C80.
  rewrite Khs in C132. rewrite Kws in C80.
  unfold BSI in HBS.
  pose proof (bs_check_ok (ds_block_start s1) ws ltac:(lia) ltac:(lia)) as (BC1 & BC2).
  pose proof (Z.mod_pos_bound (ds_block_start s1) (2 ^ 64) ltac:(lia)) as BR.
  unfold slide_fields.
  set (s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws))).
  set (s3 := set_strstart s2 (ds_strstart s1 - ws)).
  set (s4 := set_block_start s3 (ds_block_start s1 - ws)).
  assert (E1 : Z_to_le_bytes 4 (szwrap 32 (ds_match_start s1 - ws)) = Z_to_le_bytes 4 (wrap32 (ds_match_start s1 - ws))).
  { apply Z_to_le_bytes_eqm. rewrite wrap32_mod. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32).
    rewrite szwrap_eqm, Z.mod_mod by lia. reflexivity. }
  assert (E2 : Z_to_le_bytes 8 (ds_block_start s1 mod 2 ^ 64 - ws) = Z_to_le_bytes 8 (ds_block_start s1 - ws)).
  { apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Zminus_mod_idemp_l. reflexivity. }
  (* [comment removed for export] *)
  pose proof (RI_strstart m s1 (ds_strstart s1 - ws) HRI HK) as Ra.
  pose proof (CSTL_strstart s1 (ds_strstart s1 - ws) HK) as Ka.
  pose proof (RI_match_start _ _ (wrap32 (ds_match_start s1 - ws)) Ra Ka) as Rb.
  pose proof (CSTL_match_start _ (wrap32 (ds_match_start s1 - ws)) Ka) as Kb.
  pose proof (RI_block_start _ _ (ds_block_start s1 - ws) Rb Kb) as R4.
  pose proof (CSTL_block_start _ (ds_block_start s1 - ws) Kb) as K4.
  assert (E4 : set_block_start (set_match_start (set_strstart s1 (ds_strstart s1 - ws)) (wrap32 (ds_match_start s1 - ws)))
                 (ds_block_start s1 - ws) = s4) by reflexivity.
  rewrite E4 in R4, K4. clear Ra Ka Rb Kb E4.
  trim.
  destruct (Z.ltb_spec (ds_strstart s1 - ws) (ds_insert s1)) as [Lt|Ge].
  - pose proof (RI_insert _ s4 (ds_strstart s1 - ws) R4 K4) as R5.
    pose proof (CSTL_insert s4 (ds_strstart s1 - ws) K4) as K5.
    run 40%nat [false; false; false; false; false]
      [RVal (EVar 43); RVal (EVar 42); RVal (EVar 44); RVal (EVar 45); RVal (EVar 40); RVal (EVar 36); RVal (EVar 39)]
      NoPins [(41%nat, 1); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [0; ds_strstart s1; ds_match_start s1; ds_block_start s1 mod 2 ^ 64; ds_insert s1]
      (fam (ds_window s1) (ds_head s1) (ds_prev s1) (cs_input (ds_strm s1))).
    all: try solve [rewrite BC1, BC2; zcond_close].
    rewrite E1, E2, (szwrap32_small (ds_strstart s1 - ws)) in Hms by lia.
    eexists R, _. split; [exact Hms|].
    split; [exact R5|]. split; [exact K5|].
    split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
    symex_reg HR (11%bv : reg) as A11.
    split; [rewrite A13; change (2 ^ 1) with 2; f_equal; lia|]. split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A10|].
    split; [rewrite A11, szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
  - run 40%nat [false; true; false; false; false]
      [RVal (EVar 43); RVal (EVar 42); RVal (EVar 44); RVal (EVar 45); RVal (EVar 40); RVal (EVar 36); RVal (EVar 39)]
      NoPins [(41%nat, 1); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [0; ds_strstart s1; ds_match_start s1; ds_block_start s1 mod 2 ^ 64; ds_insert s1]
      (fam (ds_window s1) (ds_head s1) (ds_prev s1) (cs_input (ds_strm s1))).
    all: try solve [rewrite BC1, BC2; zcond_close].
    rewrite E1, E2, (szwrap32_small (ds_strstart s1 - ws)) in Hms by lia.
    eexists R, _. split; [exact Hms|].
    split; [exact R4|]. split; [exact K4|].
    split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
    symex_reg HR (11%bv : reg) as A11.
    split; [rewrite A13; change (2 ^ 1) with 2; f_equal; lia|]. split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A10|].
    split; [rewrite A11, szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sl3 : forall regs m s,
  RI m s -> CSTL s -> LREGS regs -> getr regs 10 = zw ws ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x17c)) : word) m s6u_rom)
    /\ LREGS R /\ getr R 12 = zw (PV + 2 * ws) /\ getr R 13 = zw ws /\ getr R 10 = zw ws
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HK HL H10. open_fw. open_lregs HL. open_ub HUB.
  pose proof HRI as (Hz & _). cellS Hz dsl_prev C112. trim.
  run 20%nat [false; false; false] [RVal (EVar 35)] [(10, EVar 39)] NoBounds (@nil Z)
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|].
  split; [exact A13|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hx : forall regs m (s : deflate_state) more,
  RI m s -> CSTL s ->
  LREGS regs -> getr regs 9 = zw more -> 0 <= more <= 2 * ws ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1a8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m' s6u_rom)
    /\ RI m' (set_slid s 1) /\ LREGS R /\ getr R 9 = zw (ws + more)
    /\ (forall r : reg, reg_in r [9]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s more HRI HK HL H9 Hm. open_fw. open_lregs HL.
  pose proof HRI as (Hz & _ & _ & MS & _).
  pose proof (RI_slid m s 1 HRI HK) as Rs.
  trim.
  run 5%nat NoDirs NoReads [(9, EVar 41)] [(41%nat, 2 ^ 17)] [more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|]. split; [exact Rs|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (9%bv : reg) as A9. rewrite ?szwrap32_small in A9 by lia.
  split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition slide_clob : list reg := [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)

Lemma slide_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) ->
  ws + (ws - 262) <= ds_strstart s ->
  let n := ds_strstart s + ds_lookahead s - ws in
  let s5 := slide_fields (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m' s6u_rom)
    /\ RI m' (slide_hash s5) /\ CSTL (slide_hash s5) /\ LREGS R
    /\ getr R 9 = zw (ws + moreof s) /\ getr R 11 = zw (ds_strstart (slide_hash s5))
    /\ (forall r : reg, reg_in r slide_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB MEMCPY PV2 ROM_local.
  intros regs m s HRI HW HK HL HBS H10 Hsl n s5. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* [comment removed for export] *)
  destruct (h_slide regs m s HRI HW HK HL H10 Hsl) as (R1 & Hms1 & HL1 & A1 & A10 & A11 & A12 & A9 & Hfr1).
  (* [comment removed for export] *)
  destruct (slide_copy R1 m s n HRI HW HK HL1 A1 A10 A11 A12 ltac:(lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & Hfr2).
  set (s1 := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in *.
  (* [comment removed for export] *)
  destruct (sl2 R2 m2 s1 HRI2 HK2 HL2 ltac:(subst s1; unfold BSI in *; dsred; lia)
              ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia))
    as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B13 & B12 & B10 & B11 & Hfr3).
  fold s5 in HRI3, HK3.
  (* [comment removed for export] *)
  pose proof HRI3 as (Hz3 & _ & _ & _ & _ & _ & MH3 & _).
  destruct Hz3 as (_ & _ & _ & Hh3 & _). unfold dsl_headA in Hh3.
  pose proof HK3 as (_ & _ & Khl3 & _). rewrite Khl3 in Hh3.
  assert (Hhb : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s5) i < 65536).
  { intros i Hi. replace (ds_head s5) with (ds_head s). apply (wf_hb _ _ _ HW). exact Hi.
    subst s5 s1. unfold slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL3 as (_ & _ & _ & _ & Q20 & _).
  destruct (hl_loop HD ltac:(lia) true
              (Z.to_nat hs) R3 m3 (arr_get (ds_head s5)) hs hs ltac:(lia) ltac:(lia) ltac:(lia) Hh3 Hhb MH3 B13 B12 B10 Q20)
    as (R4 & m4 & Hms4 & Hc4 & Hag4 & Hgr4 & Hfr4).
  cbn [hlPC hlPCX] in Hms4.
  set (h' := slide_hash_loop (Z.to_nat hs) (ds_head s5) hs ws).
  assert (Hlh' : arr_len h' = hs) by (subst h'; rewrite slide_hash_loop_len; exact Khl3).
  assert (HRI4 : RI m4 (set_head s5 h')).
  { eapply (RI_updHD m3 m4 s5 h' HRI3 HK3 Hag4 Hgr4 Hlh').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc4). intros i Hi. cbn beta. subst h'.
    rewrite (slide_hash_loop_get (Z.to_nat hs) (ds_head s5) ws i hs) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i hs); cbn [andb]; try lia.
    apply shv_shm. apply Hhb. lia. }
  pose proof (CSTL_set_head s5 h' HK3 Hlh') as HK4.
  pose proof (LREGS_via _ _ _ HL3 Hfr4 eq_refl) as HL4.
  (* [comment removed for export] *)
  destruct (sl3 R4 m4 (set_head s5 h') HRI4 HK4 HL4 ltac:(rewrite (Hfr4 10%bv eq_refl); exact B10))
    as (R5 & Hms5 & HL5 & C12 & C13 & C10 & Hfr5).
  (* [comment removed for export] *)
  pose proof HRI4 as (Hz4 & _ & _ & _ & _ & MP4 & _).
  destruct Hz4 as (_ & _ & Hp4 & _). unfold dsl_prevA in Hp4. cbn [ds_prev set_head] in Hp4.
  pose proof HK3 as (_ & Kpl3 & _). rewrite Kpl3 in Hp4.
  assert (Hpb : forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s5) i < 65536).
  { intros i Hi. replace (ds_prev s5) with (ds_prev s). apply (wf_pb _ _ _ HW). exact Hi.
    subst s5 s1. unfold slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL5 as (_ & _ & _ & _ & Q20' & _).
  destruct (hl_loop PV ltac:(lia) false
              (Z.to_nat ws) R5 m4 (arr_get (ds_prev s5)) ws ws ltac:(lia) ltac:(lia) ltac:(lia) Hp4 Hpb MP4 C12 C13 C10 Q20')
    as (R6 & m6 & Hms6 & Hc6 & Hag6 & Hgr6 & Hfr6).
  cbn [hlPC hlPCX] in Hms6.
  set (pv' := slide_hash_loop (Z.to_nat ws) (ds_prev s5) ws ws).
  assert (Hlp' : arr_len pv' = ws) by (subst pv'; rewrite slide_hash_loop_len; exact Kpl3).
  assert (HRI6 : RI m6 (set_prev (set_head s5 h') pv')).
  { eapply (RI_updPV m4 m6 (set_head s5 h') pv' HRI4 HK4 Hag6 Hgr6 Hlp').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc6). intros i Hi. cbn beta. subst pv'.
    rewrite (slide_hash_loop_get (Z.to_nat ws) (ds_prev s5) ws i ws) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i ws); cbn [andb]; try lia.
    apply shv_shm. apply Hpb. lia. }
  pose proof (LREGS_via _ _ _ HL5 Hfr6 eq_refl) as HL6.
  (* [comment removed for export] *)
  pose proof (CSTL_set_prev (set_head s5 h') pv' HK4 Hlp') as HK6.
  destruct (hx R6 m6 (set_prev (set_head s5 h') pv') (moreof s) HRI6 HK6 HL6
              ltac:(rewrite (Hfr6 9%bv eq_refl), (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl), (Hfr3 9%bv eq_refl), (Hfr2 9%bv eq_refl); exact A9)
              ltac:(unfold moreof; lia))
    as (R7 & m7 & Hms7 & HRI7 & HL7 & D9 & Hfr7).
  exists R7, m7.
  split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
    eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6 | exact Hms7]. }
  assert (Es : slide_hash s5 = set_slid (set_prev (set_head s5 h') pv') 1).
  { unfold slide_hash. subst h' pv'.
    replace (ds_w_size s5) with ws by (symmetry; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    replace (ds_hash_size s5) with hs by (symmetry; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    reflexivity. }
  rewrite Es. split; [exact HRI7|]. split; [apply CSTL_slid; apply CSTL_set_prev; [exact HK4 | exact Hlp']|].
  split; [exact HL7|].
  split; [exact D9|].
  split.
  { rewrite (Hfr7 11%bv eq_refl), (Hfr6 11%bv eq_refl), (Hfr5 11%bv eq_refl), (Hfr4 11%bv eq_refl), B11. f_equal.
    subst s5 s1. unfold slide_fields. dsred. destruct (_ <? _); dsred; reflexivity. }
  intros r Hr.
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
