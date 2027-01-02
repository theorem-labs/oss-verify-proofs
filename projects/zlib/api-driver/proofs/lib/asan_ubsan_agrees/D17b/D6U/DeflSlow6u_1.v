                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): its line-leading runs leave symex's five side-condition asserts open, each closed in its own sentence (last goal first) by symex's own tactic and run_gen's tail, the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); statements unchanged. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6u_1 () := KReplay.lz_vm "#%#&C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!sue!t|$BlkApi6u=DSLOW_FRAME6u!t'r:!t''6uC<!t$hSlow6u_13FXG4Walk5HREGS!xZ25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!{9>Z01C!y5x<ds_lookahead!tk<3mul!tl@2!tly9ds_w_sizeC9!t-Z2E17BitsLib2BR!yhe6Segs6u8s6u_segs!|^pFd!vfy>ds_lit_buf!vk$!u&oRZ!xj~indow!t-y7ds_prev!t+}!|a$!t+|strm!#3o72eq!#9e-!}d60!#3R|hash!}g$!ti:x00I8!tKZ6CatSim6msteps00C!so[8PropExec4mkstK!#=SC!#>h,!uC-4True!#7>]!#3Y27s6u_rom!#::z8fillr_pc!vVfgetr!#79^:SymEx2Expr2zw!#AR;4bool00!t8_9!t8%Tac6reg_inK!t;<list!#Cw-!sF81K!t{A2!#:Hf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#3Nk9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#FK7notK!#L@B2!vDf5cell!xyi8p!#?6%!u/<3na!~_?!sE$!#HVl6ZIface7arr_len!s~xge!#3Kh6p!#Ab$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_input!#R#rzsl_outA!#S%f!#IA+6RZmisc!syo3CST!usr5rod!unq3GDo!#RY<sub!#5Y75proj!#D+e:TreesRod6uAtrees_rod_clear!#XPs;got6u!t'%!uK=2!#49r3arr!#K9x8cs!|p&!x-<ad!#W~<6of_natC!#:h;length!u2y:cs_out_!#Q:{<cs_avail_out!x]86eq_ind!|[o<region_facts!w\=pow!#^I=t!#6~g6zp!#Glc!sr'5zp_in!sq`!~F'@!#D#$!~E$apart!#3Jo3R!#3<f!sw-9trod_ok6u!ww34Znat5Nat2Z9is_nonneg!xD<>pow_po!sN'I!#SY<!#dS<:pow!sf&!#TA72eq01!#P\;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v{$!#lK=!#PB$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ut=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#W<A1!sxA=!sx0C!zN<4find!vDE!vgF7!#aV8or!#[4`!#6c'5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@!#`m'_1_free6wf_lbs!#3l?3!sD@!|SF5!u&k2!u&$4hide!syq6hidd!#SO]!#@\59dsh_flush!s|o8!#>@%i!|x6;ZifyClasses;rew_iff_rev!#CF2Peano2lt!siB5mkrelI!#Wy?0!#=o=6inj_lt!#6?H5!#Go;3fs!#EX,5Lists7ListDef3nth!#9m<prod!~r^!y?+!#Lq%!y?$3ZRFK!t@A1!uA=sndC!#mI?;bv_unsigned!#O#q6zrh_S8!#L?<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!~6<4lxor!$0P?3!#?9twsz!u\e4DS6u>ds6u!$3-,!#B&]!#m-%4cell!vM<8eqb_spec!#9N;7reflect!#Oo=3eqb!#8T;4andb!sa=lt!sC=8lt!tkB8BoolSpec00K!#;{96Forall02I!vj_!#{b$8sidecond!#HJ`!st+c_deno!#Yn_!#}L+3mkE!#<z<app!t5i6NoVa!#so]!|S83dfF!|P\!#`i??ds_dyn_ltree_fc!t4~yn_d!t4'!x@iF0'K!zto5!st_!$,`,4e!#U9$!tjo1K!$KZ?5Instr;branch_!sX$2!uDp!tNU5!#7De<cell_read_a!#hH88!#hH$_!#Vk69SatDivModCZ_mod!#a$%!#a/'!#KQF1!#6};9mod_small!#MQA9and_morph!sOB6eq_if!$%_88!#N}$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#O{Dapp!$7md3rd!#j1_!$7l-ed!$+~C1!$U6:?!s<26BvBase=bytes_le_to_Z!#<8B1!#;Be9scs!#;Cn=!tj%_of_rev!#ii73and01!#3:o3!stp8!v%i7pins_okI!tjo0!#^5D4!{Gkvv!v#i8vb_goal!$<'l;LmatchModel8wb_range!t+yp!t+'!vsi3vf1!vtjf!vt'!zlirg!su$!#Hle6!#|?$00K!srm!#5Bf7flat_ok!sqf6sok!spb!x8-!wA&!x8j;symex!#ps$C;!sxZ!#UJ0!$Mp/dsCu!xHf9sym!$ey%1!z3gsentry00I!tip!#Pnf3run!xIj!uZ$!ti%!$X>=N00!#fn@5bv_eq!|agregs!|ak_reg!#4|jchang!$K2`!st-sr_pi!$N^`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Dyd!vF+_log!{+A4BvWf!$/|9x01!$\Dz9HREGS_via!#P6;tra!yDh6s!$L?c!{+,:!$[T$_!$Ce:6eq_sym!$3,<eqb_neq!$+_E!$%b85Fals!$5C>6ltb_ge!#UWS!#~J6!$4h:2!#T<C5Psatz06!sOK5!sOK7!sOK2!uFN1".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition dsCu : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrU.f_deflate_slow + 0x98)); (addr! (AddrU.f_deflate_slow + 0xb8)); (addr! (AddrU.f_deflate_slow + 0xc8)); (addr! (AddrU.f_deflate_slow + 0xe0)); (addr! (AddrU.f_deflate_slow + 0x1ac)); (addr! (AddrU.f_deflate_slow + 0x1b0)); (addr! (AddrU.f_deflate_slow + 0x1f0)); (addr! (AddrU.f_deflate_slow + 0x208)); (addr! (AddrU.f_deflate_slow + 0x230)); (addr! (AddrU.f_deflate_slow + 0x23c)); (addr! (AddrU.f_deflate_slow + 0x490)); (addr! (AddrU.f_deflate_slow + 0x498)); (addr! (AddrU.f_deflate_slow + 0x580));
       (addr! (AddrU.f_deflate_slow + 0x3c4)); (addr! (AddrU.f_deflate_slow + 0x5c4)); (addr! (AddrU.f_deflate_slow + 0x5d8)); (addr! (AddrU.f_deflate_slow + 0x648)); (addr! (AddrU.f_deflate_slow + 0x658)); (addr! (AddrU.f_deflate_slow + 0x688)); (addr! (AddrU.f_deflate_slow + 0x698)); (addr! (AddrU.f_deflate_slow + 0x6b8)); (addr! (AddrU.f_deflate_slow + 0x6cc)); (addr! (AddrU.f_deflate_slow + 0x6d4));
       (addr! (AddrU.f_deflate_slow + 0x7bc)); (addr! (AddrU.f_deflate_slow + 0x81c)); (addr! (AddrU.f_deflate_slow + 0x884)); (addr! (AddrU.f_deflate_slow + 0x894)); (addr! (AddrU.f_deflate_slow + 0x8ec)); (addr! (AddrU.f_deflate_slow + 0x8fc)); (addr! (AddrU.f_deflate_slow + 0x914)); (addr! (AddrU.f_deflate_slow + 0x918));
       AddrU.f_fill_window; AddrU.f_longest_match; AddrU.f__tr_flush_block; AddrU.f_flush_pending; (addr! (AddrU.f_deflate_slow + 0x954))] [].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSLOW_FRAME6u DSLOW_FR6u.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DSLOW_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DSLOW_FRAME6u DSLOW_FR6u).

Let HL : ZRH6u DSLOW_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw flush /\ getr R 19 = zw (S + 5888) /\ getr R 20 = zw (S + 212)
  /\ getr R 27 = zw (S + 2504) /\ getr R 21 = zw (Z.lxor (S + 212) (-1)) /\ getr R 18 = zw (Z.lxor (S + 2504) (-1))
  /\ getr R 22 = zw 18446744073709551615 /\ getr R 23 = zw 261 /\ getr R 25 = zw 3 /\ getr R 26 = zw 32 /\ getr R 24 = zw 31.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 19; 20; 27; 21; 18; 22; 23; 25; 26; 24]%bv = true ->
  HREGS R'.
Proof.
  intros R R' L (A8 & A2 & A9 & A19 & A20 & A27 & A21 & A18 & A22 & A23 & A25 & A26 & A24) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X19 & X20 & X27 & X21 & X18 & X22 & X23 & X25 & X26 & X24 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

(* [comment removed for export] *)
Definition LOC (m : word -> option byte) : Prop :=
  cell s6u_segs m (SP + 16) 8 4294967295 /\ cell s6u_segs m (SP + 8) 8 4097.

Lemma LOC_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSLOW_FRAME6u in Hsp.
  unfold LOC. split;
    (eapply (cell_agree_out s6u_segs (GDo (ds_strm X)) m1 m);
      [exact HAG | intros x Hx Hin; exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold DSLOW_FR6u; lia)) | lia | cbn; lia | assumption]).
Qed.

(* [comment removed for export] *)
Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (19, EAdd (EVar 32%nat) (ELit 5888)); (20, EAdd (EVar 32%nat) (ELit 212));
   (27, EAdd (EVar 32%nat) (ELit 2504)); (21, EXor (EAdd (EVar 32%nat) (ELit 212)) (ELit (-1))); (18, EXor (EAdd (EVar 32%nat) (ELit 2504)) (ELit (-1)));
   (22, ELit 18446744073709551615); (23, ELit 261); (25, ELit 3); (26, ELit 32); (24, ELit 31)].

(* [comment removed for export] *)
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat);
   (22, ELit 18446744073709551615); (23, ELit 261); (25, ELit 3); (26, ELit 32); (24, ELit 31)].

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

(* [comment removed for export] *)
Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

(* [comment removed for export] *)
Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
(* [comment removed for export] *)
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.
(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (as this family's
   Lmatch6u_run speed edition          / BuildTree6u_5): symex_open = E1/SymEx2Tac.symex word for word (its `run` written
   as E1.SymEx2.run, the same constant, so that no later import can shadow it), except that its five side-condition
   asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch, symex_sound with R HR Hfr Hms, is
   finished in the same sentence, goal 6); ob_sc .. ob_sok = the tactics symex runs in those branches, word for word, then
   run_gen's tail on their leftovers (ob_tail); run_open / runT_open = run_gen HPINS / HPINST over symex_open. The engine
   is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
(* run_gen's tail, on one leftover goal *)
Local Ltac ob_tail :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
(* the three heavy asserts one side condition per sentence: ob_X_pre = ob_X's splitting part, ob_X_one = the rest of ob_X
   on one resulting goal (the same tactics, in the same order: ob_X = ob_X_pre; ob_X_one) *)
Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
(* a goal that ob_X_one leaves open (a       showed it): ob_X_one's closers are all `try solve` and change nothing when
   they fail, so its leftover is the goal after ob_X_one's other steps; ob_X_left takes only those steps *)
Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.  (* every step of ob_fb_one is a `try` that failed on a left goal *)
(* run_gen over symex_open: the same arguments and the same fresh names R HR Hfr Hms; goals 1-5 = the five asserts,
   goal 6 = the run goal (run_gen's tail leaves it alone: it holds HR : regs_ok ..) *)
Local Ltac run_open_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_open_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT_open fuel dirs rds pinsx vbx pvx X := run_open_gen HPINST fuel dirs rds pinsx vbx pvx X.

(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSLOW_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSLOW_FRAME6u, DSLOW_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P19 := fresh "P19" in let P20 := fresh "P20" in
  let P27 := fresh "P27" in let P21 := fresh "P21" in let P18 := fresh "P18" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P24 := fresh "P24" in
  pose proof HRG as (P8 & P2 & P9 & P19 & P20 & P27 & P21 & P18 & P22 & P23 & P25 & P26 & P24).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].


(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSLOW_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation avail0_st := DeflSlow6_3_free.avail0_st.

Lemma avail0_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x98)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_slow + 0xb8)) : word) M s6u_rom)
    /\ DI m1 M (avail0_st X)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hs0 Hl1 Hsl. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  run_open 12%nat NoDirs [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 65537)] [ds_strstart X; ds_lookahead X] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  clear_aparts.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchAvailable; KStrstart; KLookahead].
  ex2. split; [exact Hms|].
  split; [eq_DI; unfold avail0_st; st_close idtac|].
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <? 262 then ((waddr! AddrU.f_fill_window) : word) else ((waddr! (AddrU.f_deflate_slow + 0xe0)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0xb8)) : word) m s6u_rom) (mkst R (head_pc X) m s6u_rom)
    /\ HREGS R
    /\ (ds_lookahead X < 262 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_deflate_slow + 0xc8)) : word))
    /\ (262 <= ds_lookahead X -> getr R 10 = zw (ds_lookahead X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi].
  - run_open 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [intros _; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (AddrU.f_deflate_slow + 0x6cc)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrU.f_deflate_slow + 0x6d4)) : word)
  else if ds_lookahead X <? 3 then ((waddr! (AddrU.f_deflate_slow + 0x1ac)) : word) else ((waddr! (AddrU.f_deflate_slow + 0xe0)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0xc8)) : word) m s6u_rom) (mkst R (fillr_pc X) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6u_1 ()) [] "#3_Jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg008@S1Ef2f1f0O<g009ZS1Ff4O1g00;8S1Gg00;SS1Hg00;oS1Ig00<MS1Jf2O1O2Q1HQ!s2%g00>0S1Kg00>MS1L!uf/Mg00>kS1N!tQ$O1O2S1OO2O2f2Q!u#HQ1DQ1Ef5f4f3O<Q!td$@KS1Pg00ARS1QQ!t?&!s%+1!wE71!s/11!to+RO1S1SO1S1TO1!s$,S1UO1S1V!s:/O1S1W!t=71Q!sO5X!tf:1Q1U!sR1O1S1Yg00Bd!uy=O6S1Z!vF1Q!w7$D3S1[!vz&!t@$!yw$\O2S1]f5f4O;!vQ%EXS1^!w5M6f5g00FgS1_!y$&HGS1`!s2&IeS1a!s2&KCS1bf4O1O?!t8%LaS1cg00M;S1dQ1Nf4O1Q!xn,3Q1GQ1cQ1dg00MYS1e!sG%e!sG-cQ1dQ1[!s?%!uT'O3O2O2O2g00O<S1fQ1>!s%$Gg00OVS1gQ1Qg00P_S1hp,2fxf9g00QfS1iQ1<!wT1!y9>1Q!}P%j!wc,k!s,%l!w{3mg00RIS1nO3S1of7g00ReS1pO5Q!tQ'0g00T6S1qf6O1f7Q1pO5!uy&Ff0O1!v''=g00UWS1rf0Q1iQ15!t~'4O1S1!xJ$!t4$tO2S1ug00V^S1vQ1Jf6!t\$3Q16Q15O1S1wQ!wE$WhS1xg00XHS1y!tV$YUS1zQ1wQ1tQ!s/&!t8+1!t8&{!t8&g00Z5S1|Q1wO1S1}O3O3S1~!wD$ZUS20O3S21!u1%Q1rf2f1O2S22Q1rf;f1O2O3!#4T$i201rpB1120!x,%i211RpB0121O2f0Q1PQ1QQ1WQ1XQ1YQ!{L5]f7f6!{,$Q!{$O9f8Q1_f7O1Q1`!s,%a!s,%bf7!zl&!z$'N!s?%!zb6Q1e!sB%!z]77!z]7!tvS:f9Q1_f8!tv%!s,$a!s,%bf8!tv48!tv>8!tv;8!tv5Q!|N-Q!|I$!zq+=Q1of;Q!{,1Q1qf:O1!s>&!{$8Q1uQ!zQ%:!zQ'wQ!y:+!y1%?!y1/!y+/!y#/!v[N<f;Q1_f:!v[%!s,$a!s,%b!tT$!v[1;!v[>;!v[;;!v[7!s{-<!s{><!s{;<!s{3!wV>AQ1of?!wV6>O1!s>&!wVB>!wV<C!wVG!u`'>!u`>?!u`;?!u`5!s]-@!s];@!s]1!v=>EQ1ofC!v=6BO1!s>&!v=BB!v=<G!v=MefB!uB;C!uB1g00[5!#5JCEfDf=!#@~&\@S23!sY/fE!sR'fDO8!sK%]QS24Q1Q!sB%fDO4!s>%^aS25fD!uq$g00`>S26!sM'p!sM,aMS27!tY+fE!vS$g00bZS28!sz%g00cdS29!vn%28fEg00e2S2:p,1pO1Q1]O3!#:j$fES2;!uy$A!sw&0O1g00f^S2<Q1@O1S2=O3O1S2>Q!sP'!w6$1Q!s?%!#95&21x!w@$!w>$!s$,!tP$!v21F!v2+E!v2$Q!v,%!s=$fE!u^$Q25fE!xs%!u{%F!sV&!sC%!uv-F!u[+!sf$Q!ul-FQ!ug3Q!u;/H!u;4!u65!{6>JQ1ofH!{66GO1!s>&!{6BG!{6<L!{6F!vs2H!vs+G!vs/I!vs$H!vs+H!vs/I!sV$H!vs5I!vb+I!vs3I!vsAK!vsH!tl'J!tl$I!tl+I!tl/J!tl$I!tl5J!t[+J!tl3J!tlAL!tlD!x_>NQ1ofL!x_6KO1!s>&!x_BK!x_<P!x_G!vQ$L!vQ$K!vQ+L!vQ/M!vQ$L!vQ5M!v@+M!vQ3M!vQAO!vQF!tW$M!tW/N!tW$M!tW5N!tF+N!tW3N!tWAP!tWB!x$>RQ1ofP!x$6OO1!s>&!x$BO!x$<T!x$G5fO!v</Q!v<$P!v<5Q!v'+Q!v<3Q!v<AS!v<D!tK'R!tK$Q!tK5R!t:+R!tK3R!tKAT!tK@!w_>VQ1ofT!w_6SO1!s>&!w_BS!w_<X!w_G!v0$T!v0$S!v05U!uw+U!v03U!v0AW!v0B!t61V!s}+V!t63V!t6AX!t6>!w>>ZQ1ofX!w>6WO1!s>&!w>BW!w><\!w>G!us-X!ub+Y!us3Y!usA[!us@!sh$Z!sy3Z!syA\!sy<!vl>^Q1of\!vl6[O1!s>&!vlB[!vl<`!vlG8f\!u^3]!u^A_!u^>!sf$^!sfA`!sf:!vD>bQ1of`!vD6_O1!s>&!vDB_!vD<d!vDI`!uKAc!uK:fV!#RJOcfbQ1_faO1Q1`!s,%a!s,%bfa!#_e+g@S2?Q1Qfcg00hIS2@!ti'LQ13O1g00iWS2Ag00j6S2B!s8$jUS2CQ1dQ1_fbO1O2g00kmS2D!s:/O7!x3$!t'+mES2E!t''MQ2A!s%$BO1O1S2FQ!sw&`!sc%Q!sr&`!sr9nQS2G!sr-!se+a!se1a!se-g00o]S2H!sj&10nS2I!sj%!v`&1SQ1b!sX$6!sV$12:S2J!sV$!sH$!sD'!#Lq$13IS2K!sA23!sA%4cS2L!wrMdfc!sg'<g0166S2M!sK$!vk&!u~&!uF&!sQ'5O!#<F'!~w@gQ1ofe!{Y6dO1!s>&!{YBd!{Y<i!{YG!w}$eQ!yq3!xn'!x&'_!t6$!x&+!s5&!xi/fQ!yX0!yK-e!yK1e!s`6!yF:!s`0a!s`0H!s`&!y<7e!y<&Q!y7%f!xt+e!y7&Q2K!s<2!#5k$!y,Ngff!sb'<Q!y$-e!y$%!s,$!u$$!sL'!y$2!us'g!vU<f!vU1f!vU3g!vU<!s`0a!s`0H!s`&!vU7f!vU1g!v?+f!vU-!s<1!vUThfg!sb'!vU0f!vU%!s,$!u$$!sL'5!|UHkQ1ofi!|U6hO1!s>&!|UBh!|U<m!|ULi!x:<h!x:1h!x:3j!x:<i!x:1i!x:3j!x:9i!x:1j!w|+i!x:-!s<1!x:Tkfj!sb'!x:0i!x:%!s,$!u$$!sL'5!{g7k!uq<j!uq1j!uq3k!uq9j!uq1k!u[+j!uq-!s<1!uqTlfk!sb'!uq0j!uq%!s,$!u$$!sL'5!{'FoQ1ofm!{'6lO1!s>&!{'Bl!{'<q!{'Lm!wV<l!wV1l!wV3n!wV9m!wV1n!w@+m!wV-!s<1!wVTofn!sb'!wV0m!wV%!s,$a!s,%!sL%5!zG0!u5$o!u59n!u51o!tw+n!u5-!s<1!u5Tpfo!sb'!u50n!u5%!s,$a!s,%!sL%5!ycDsQ1ofq!yc6pO1!s>&!ycBp!yc<u!ycG!vr$q!vr9p!vr1r!v\+q!vr-!s<1!vrTsfr!sb'!vr0q!vr%!s,$a!s,%!sL%5!y#-!te$s!tO+r!te-!s<1!teTtfs!sb'!te0r!te%!s,$a!s,%!sL%5!xWBwQ1ofu!xW6tO1!s>&!xWBt!xW<y!xWG!vJ$u!v4+t!vJ-v!s<+u!vJWwfv!sb'!vJ0u!vJ%!s,$a!s,%!sL%5!x/+Kfw!tJ+v!tJW!vw$!sb%!tJ0v!tJ%!s,$a!s,%!sL%5!wl@{Q1ofy!wl6xO1!s>&!wlBx!wl<}!wlGKfy!v/+x!v/W{fzQ1bfy!v/3y!v/%!s,$a!s,%!sL%5!wQ&!t2N|f{Q1bfz!t23z!t2%!s,$a!s,%!sL%5!w9=p+01@Q1of}!w<6|O1!s>&!w<B|!w<;p+01B!w?G!uuN~f}Q1b!tB$!#x|$17FS2Nf~!ti$!sn%!s3&Q27g018[S2O!sz@Q1bf}O1O8!v,$f~!xf&8f~g019kS2P!sS'O2S2QQ1DO!#XC2p+01A!#c3@!wq-!tm$`!s,%a!s,%bf~!wqEDQ1o!vr$!wt5!tO$O1!sD,!wzA!sU&!w}=F!w}C!s@%f0Q2N!ss&!wE+!tS$!wH'Q!wCE!t['!wF$C!sd%!wI&!uF%!w:=D!#gGB!t`,C!t`RB!t`'D!sd%!t`-C!t`>E!#d|>!xr,!t`+`!s0+a!s0+b!s0&!x~CH!x~&F!x~9E!x~%F!x~JE!x~?J!x~K!w7,E!w7RE!w7'G!u+$!w7/F!w7>H!#i5B!tNKF!tN'H!tS$!tN/G!tN>I!#g&<!x]1G!x]+G!x]+G!x]+G!x]EL!x]&J!x]9I!x]%J!x]JI!x]?N!~]M!v}KH!v}'!tL&!v}-J!v}>L!#k%Ap+01K!sf>M!#k%:!wc1K!wc+K!wc+K!wc+K!wcEP!wc&N!wc9M!wc%N!wcJM!wc?R!wcM!v=$M!v=>P!v=IN!v=+N!v=+N!v=+NO1O5g01:Hg01:cS2R!t%$O1g01<BS2S!s5&f>O3Q!sC/=]!s5&QO1Q!sM%QO1f?O3!s4-!tZ3Q!tZ+Q!tZ+Q!tZ+Q!wq%!vs%d!#eq'p+01RO1O2Q1O!wE&!sF/`!sF-!$=I6!#U6&!sM-e!sM2g01>8S2Tg01?LS2U!t^&RO!w#$!s5$!sW&1S2V!t'-g01@kS2Wg01AHS2Xg01AhS2Y!sA%BHS2Z!sr/O2O1S2[g01CiS2\!sA/S2]O2Q2WQ2XQ!sf$Q!sa%!tF'O2S2^O1S2_Q!s_%!s?/`!ta&HQ1IQ!so$1HQ2_Q2[!ys%!#<A&!{k?W!{k&U!{k9T!{k%U!{kJT!{k?Y!#E-E!xq5T!xqBU!xqIU!xq9Q2TQ!xg+U!xg%!xX/!wa6!sO'!xD%aQ!x?+!s<$S2bO2Q!wa2b!wa,a!wa1!uH7V!uHIV!uHFV!uHKV!uH,c!uH,!s<$S2d!uH5d!uH,c!z%K[!z%&Y!z%9X!z%%Y!z%JX!z%?]!z%S`!sy'!w?FY!w?FY!w?KY!w?,e!w?,!s<$S2f!w?5f!w?,e!y_>!tw$Z!twFZ!twKZ!tw,g!tw,!s<$S2h!tw5h!tw,g!y6I_!y6&]!y69\!y6%]!y6J\!y6?a!y6Sa!sy'!vnC]!vnK]!vn,i!vn,!s<$S2j!vn5j!vn,i!xe2!tN/^!tNK^!tN,k!tN,!s<$S2l!tN5l!tN,k!x<Gc!x<&a!x<9`!x<%a!x<J`!x<?e!x<I!vE/`!vEKa!vE,m!vE,!s<$S2n!vE5n!vE,m!}R4!t/7b!t/,o!t/,!s<$S2p!t/5p!t/,o!wLEg!wL&e!wL9d!wL%e!wLJd!wL?i!|bM!u~7d!u~'!u{,!s9&!ux3!sE'e!sE&!v+&!sx4!sF&!s&$2!sf6f!sfBf!sf,!w'Ak!w'&i!w'9h!w'%i!w'Jh!w'?!#}LF!u]2h!u]Bi!u],g01ELS2q!#5O,_p+01!#zQ$1d!#vJ$p+01l!$0%;f0!$/t'!v:$!t&$7i231z!tr$3ftQ1OfEO6!st,k!$0w<1O!su0!#{t&!tr0`!t7+!tr0m!$$F1!th,!sW$!#x7%!tc&q!#>6+fB!tj/l!$%42!sN+!st0k!tg7a!t6+!tg0n!#z&1!tg,!sW$m!tg0n!#9g+f?!tg/!#zp3!sN+!st0!u]&g01Eh!#f2B5flushp,2ra!#Ud,p,2HHO<!zl$!|S%D!sD$!yj$!s0$g01GAS2rQ1M!$pz&!s%/!$y~$2!#M_%tO1S2uO1S2vO2S2wO2S2xO2S2y!t0-Ip,1SO2S2z!zv$W!#va$!$ye:!s+%{O1S2!s'$!#iU$!s$-S2}O2S2~Q!t=$30O2S3!}5%Gg01G^S32!|B$!zD&O2S33!tG%!zX-OO2S34!si$O2S35!t}/!y;+O2S36!sa'E!sa07!tL&8O2S39!sd1G!sd,:!sd'!xL+K!vv$!#?]'!tL$;!ss&<O2S3=!ss1:!ss,>!ss'!$CE,2S3?!sd&@O2S3A!sd1I!sd,B!sd'I!}T-!wH-2sO1S3C!w-+2S3D!t$&EO2S3F!t$/g01H:S3G!z/$O!#4@&WQ!s8+Q2`O2!v}+H!s_/IFS3I!s_,32!s_$!s8'!|}&2VO2S3J!sj-KO2S3LO2S3MO2S3NO2S3!wQ$PO2S3QO2S3R!#8i$2yQ3R!#84?23!#84$21!#84720O1!sD,!#84C20!#84=25!#q8F!u$%GQ31Q3Q!u1A7!u1&5!u194!u1%5!u1J4!u1?9!u1F!u$&GQ35Q3P!u1A;!u1&9!u198!u1%9!u1J8!u1?=!u1G!u$%GQ39Q3O!u1A?!u1&=!u19<!u1%=!u1J<!u1?A!u1G!u$%GQ3=Q3N!u1AC!u1&A!u19@!u1%A!u1J@!u1?E!u1G!u$%GQ3AQ3M!u1AG!u1&E!u19D!u1%E!u1JD!u1?I!u1G!u$%GQ3FQ3L!u1AK!u1&I!u19H!u1%I!u1JH!u1?M!u1G!u$%GQ3HQ3K!u1AO!u1&M!u19L!u1%M!u1JL!u1?Q!u1GHQ3Kg01JQS3Sg01KgS3T!#An$!#oa$Q2}g01M8S3Ufnp+01bg01NOS3V!#GE12N!#:x&WO1S3X!#;l&XQ3W!s>%YQ3VQ2^O1S3Z!sD'_O2S3[g01O4S3\Q1MQ2vO2S3]Q!#?O$1MO2S3^!sU'v!#:r$1IQ2w!#lz&S3_!s/'`!sN&!s\%ag01O\S3bg01P8S3c!t,%f1O3pB0000i242Ha!v+$4S3dQ3aQ3b!t9'!t-+!vX$4S3ef1g01P\S3fg01Q6g01Q\!t<'O2Q3^eS3gO1S3hQ3_p-0Q1dQ1|g01R=S3iO1g01RiS3jQ!s3&SIS3kQ1df!v<$lg01SgS3mQ1d!sE$TES3ng01TiS3o!s;'UTS3pg01V3S3qQ3qg01VSS3rg01W3S3sQ!sQ&Q3pQ!sG$Q!sB%WS3t!sB:X;S3u!#kW$XfS3v!u,$IO2S3wg01YIS3xg01Z0S3y!sA$3O2S3zO4g01ZSS3{O7S3|g01[3S3}!t27f3O6S3~O7S40Q2<Q3qO1Q3|O8g01[W!sX,rO2S41g01\9f0f2Q3fQ1xg01\kS42O2S4!%&#$xg01]Kf0f2O2Q42O3dg01^7!u,%f1O3O4S44i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!x{$8i294__p!s4%9S45!x<'!#BG%f0O!%:D$46!s7&!s3$7!yG-8!s+$9S48f0Q30p,1SfOO3i2:7__arith!tG$:i2;6__sat3!s6$;i2<!s6%2!s6$<!s<'=5cstr0!s5$=i2>4cstr!s4$>Q3XQ3YQ3ZQ3[Q3]Q3`Q3dQ3eQ!|_%1LQ1;O1S49O2S4:Q!|\+49!|\,rQ1M!s7$S4;!|g+4<!s/'=!|&&!|R%49!|R,!|L&4>!|L0!sk,!|L&4?Q3hQ4<f4Q!|2$4@!|2/!{x$Q!|$&Q3lQ!{l&Q3n!yg7Q!{N9Q3~Q!{L9Q!{G'^VS4AQ1dQ3zQ!{P%2}O2O3S4BQ!{M$_9S4C!sG$!{n%MO2S4DQ10Q2uO1O3S4EO4Q3{O7O7S4F!{5,!tF>Q!t'$Q!s~%4DQ1<O3S4G!sn'8Q41Q44!zg%!z[%!zR%!zJ%!zB%!z?+f1!#J+$f0!u1$!#I8&4H!s=&1!s=%!wG2!zL&f0Q2z!zI$RO3!z>'?!z-%!tI%?!z-%!z:1@!sH%!tq%@!sN-=!z?%O:!#P,$_\S4I!tV$~g01`6S4JQ3!#tE$!s>$g01aAS4K!s;$!#Qn$!sT$}!#3v$4LO2!sQ'!si%bLS4M!si0Q2WQ!s9&!#RD3RO1S4NO1S4!$|:$1S4PO2S4Q!t9&!t-%O2Q3SQ!#;''P!#OX-Q3Ufop+01_Q!#:~4!s{%2S4RO1!#:{+4!#{y$!}36hQ3_Q45Q!~`%@!t6+f@!wB'!w25!vt/g01cZ!#Vn%3HWF!#`%+!#[@%!%8W+!}}%!%Nz'!#V^+9O1S4SO2S4T!up%!uL4P!uL'U!uL0U!uL:4:Q4=Q4>Q4?!#3e%4SO2!#3Z,S!#3Z'4T!#3O+V!s/%!#3L0S!#3L2!#3I0T!#3I0Q3hQ4VQ4@Q4<f7Q3gO1!#3I,!#3L3g01doS4W!~&$kQ1df2O2f1g01eMS4X!}a$O4!#3oZ!#;-84O6!~gB!#4&%g01ekS4!wP$!#<D%!%X5%2S4Z!#4&&\O2S4[O3O3S4\Q3xQ!#4&,!#4#I!s]%!#3qJi2A4__x!#DN$A!#4#0dQ1Gf2!#4&'1Kf1!tp$!#41'!#4-'1Kf2!sA'!#457A!#4;'3>!zt/!|-'GO!tp%:i2B!#4$$7!s6$B!#4$,!|D5!#4F%i2C!sZ%!uP%C!s`-!|f&i2D1H!s1$DO:Q1G!#3_%3?Q!#4]1Q!#4X%!#[n,!zZ$]!#4]%]!#4],3?Q!#4X24Q!s_/!sT%O2g01fNS4^!tG,2~!#4x&!#aA-!%V[7!sA%7O1S4_O1S4`!#\?'!s$4S4a!tX+!#aE;!#aN0!su%S4b!sx;c!#6G/!u5-W!#7E-1WQ!#6v$d!#6v1S4ef!#jZ$gaS4fQ4eO1Q!v$/3?Q!u+-4c!v^5!sO,!tB-4d!w/7S4gf!s6$fQ4g!~n$i6!#fUdHQ1I!sN'O2S4hQ1H!s6'!w-$4O1S4iO2S4jO2p+02H!$}pNp+02Up+02T!#l5$2SO!$7w%!s0%a!s0+b!s0&!%QN$!#ib&2U!$w0D!t,$!vI$!#mF,!s8%!$mi,!ss&!$nN8!si4`!si>!$g48!si4a!si3H!si,!$a:5!sT'!$a=+!sR$!sI$!sE-!$\8%!sB83!sB$L!wcPV!t`%!sk,<!$<p02T!ww+T!ww+T!ww+TO!$}qKp+02Y!#V'%W!#V'8V!#V'$W!#V'I!$4%$!#V'9[!#dxF!xD'W!y|IV!y|4V!y96X!y|?W!y|4W!si9!y|=W!y|4W!y|6X!y|<W!y|4X!y`/W!y|1!sB4!y|WY!t`%!sk,!y|3W!y|+W!y|+W!y|+WO!$~m:!t'$!w6?X!w64X!w66Y!w6?X!w64X!w66Y!w6<X!w64Y!vr/X!w61!sB4!w6WZ!t`%!sk,!w63X!w6+X!w6+X!w6+XO!%#NIp+02]!~2&[!~29Z!~2%[!~2JZ!~2?_!~2O[!y,?Z!y,4Z!y,6\!y,?[!y,4[!y,6\!y,<[!y,4\!xi/[!y,1!sB4!y,W]!t`%!sk,!y,3[!y,+[!y,+[!y,+[O!%$A8!t%$!vI?\!vI4\!vI6]!vI<\!vI4]!v,/\!vI1!sB4!vIW^!t`%!sk,!vI3\!vI+\!vI+\!vI+\O!%$qGp+02a!|N&_!|N9^!|N%_!|NJ^!|N?c!|NO_!x@?^!x@4^!x@6`!x@<_!x@4`!w|/_!x@1!sB4!x@W!tt$`!sk-!x@3_!x@+_!x@+_!x@+_O!%%[6!t#$!u\<`!u\4a!u@/`!u\1!sB4!u\W!sc$a!sk-!u\3`!u\+`!u\+`!u\+`O!%&&Ep+02e!zt&c!zt9b!zt%c!ztJb!zt?g!ztG!wS'c!wS<b!wS4d!w7/c!wS1!sB4!wSWe!sp$!sk-!wS3c!wS+c!wS+c!wS+cO!%&c4!s}%!tj-d!u-1!sB4!u-Wf!sp$!sk-!u-3d!u-+d!u-+d!u-+dO!%'+Cp+02i!yY&g!yY9f!yY%g!yYJf!yY?k!yYG!v}'g!va/f!v}1h!sB/g!v}Zi!sp$!sk-!v}3g!v}+g!v}+g!v}+gO!%'_/!sx%!te-h!teZj!sp$!sk-!te3h!te+h!te+h!te+hO!%'zAp+02m!xb&k!xb9j!xb%k!xbJj!xb?o!xbG!v\$k!v\/j!v\Zmp+02l!sk&k!v\6k!v\+k!v\+k!v\+kO!%+OVp+02n!vv&!sm$l!tG6l!tG+l!tG+l!tG+l!$oUC31!w{&o!w{9n!w{%o!w{Jn!w{>33!w{G!v>P30!tk&b!tK'<!w'$N!sB$!ts$!su&!s6+!$u>K2o!$u>%31!sd%!yO%!s8$0!$q?<32!%+lJ!tb+`!s0+a!s0+b!s0&!x,C5!x,%33!x,832!x,$!sD&!x,D32!x,?7!x,C!s@%!%+x&32!wF23!wFQ!t[$!w4$4!sd%!wF-3!wF>5!%+xK34!t`R3!t`'5!sd%!t`-4!t`>6!%+xK!t`%`!s0+a!s0+b!s0&!x~C9!x~&7!x~96!x~%7!x~J6!x~?;!x~K!w7,6!w7R6!w7'!s'$7!w7/7!w7>9!%+xi37!tN'9!tS$!tN/8!tN>:!%+xI38!x]+8!x]+8!x]+8!x]E=!x]&;!x]9:!x]%;!x]J:!x]??!~]M!v}K9!v}';!tL%!v}-;!v}>=!%+xD3<!sf>>!%%aG3<!wc+<!wc+<!wc+<!wcEA!wc&?!wc9>!wc%?!wcJ>!wc?C!wcM!v=$>!v=>A!v=I?!v=+?!v=+?!v=+?O!%+x$jLS4k!#=iB!#tx=Q2Fg01kaS4lg01lLS4mQ2F!%q&&!s%/FO1S4nO1S4oO1S4pO1S4qO1S4rO1S4s!$'p%!$,@$8O1S4tO2S4ug01ldS4vg01mIS4wQ1dQ4mQ2XQ32g01mhS4xQ2FQ1MQ3fQ1!$5|&yQ4sQ4t!s:&!sr%zO<!$-243!$LU$2S4{O!$-2-{O1!$0X=!$8t2!$+2%!$+0+!$&#?Dg01nJS4|!$&{%!tm%}!$&7%!$&5:Q4uf!$<a$!$1bAO4O>Q28!x>%g01o1S4~!v9$dg01oNS50g01ojS51!s<%O2S52!x8$20JQ1D!xr%2sp!xw1O6S53g021\S54!s`%Q1IQ1IO4S55O4S56O3g022<S5!$A8$dQ56O3!{+%1GQ1H!#rI'g022YS58Q1<f0O2S5!$>=%59Q34O2O2S5:f4f1!&`U%2S5;O2i2E2Hx!|A$E!s+$2Q1=Q5:!|,0!%E@1!sQ$!|,$!{Na4nQ4lQ4m!s/$!zl'L!$dW,5<!x6%5=Q4vQ!zg1Q4xQ4nQ5<!zN&5<O2!z_&!zT:!&I2$2S5>!zT/5>!zT}!zI%5<O2S5?Q4|Q!zOE5=!zOVQ!zJ'Q50Q52!v6$3Q!yV%@O3Q!yQ,@!yQ2!#mh&!yB/7!yB%Af6f1Q5;!#6O%!y4/A!y40F!y4zo!y4'o!y4,\!y#&B!y#:oQ1\!#4c&\O2S5C!y&AD!y&'D!y&0D!#4X}[!xwJB!xwgo!xw,E!xw0E!xw2G!xw6;!xw%Ff8!xw;F!xw0H!xwzq!xw'q!#3,/RO1S5G!y#&H!y#:qQ5G!#3$&G!#3$BF!x|'I!x|0I!#3$~!th'S5J!y/JH!y/gq!y/,K!y/0K!y/2I!y/6D!y/%Lf:!y/;L!y/0J!y/:g023CQ1D!y-/!#;i3p,2HLO8!st$dg024YS5!&J`$!xh%NQ1IO3g0259!sqK32!$vV'g026O!s^P!$rv,g027h!u6PQ5M!vq,!u6%O!u6'9A!tVR:!tV-:X!scQ!$t+,g02;m!u<U!#vK+O2S5P!u<'=D!sqUE!sq0Q!sq'>[!sqK4I!uM'!$ur,!t-%3J!su$!u]$@0!tjLHQ1!uZ,!sc$AF!scRE!sc-B\!weL3p+03RQ1Fp+03W!#M1/rp+03X!&qA%4t!&rF$5RO2Q1v!{5$!#fi%!sU71M!sU&S!sU$Q!%fW'!$Dj$;O1S5TO1S5UO2S5VO1S5W!st>LQ4_O1S5X!s|&Y!tS&!$Ap%1!saA`O1S5Z!sa&[!t_&!%$i8!$|P'|!#DA$!%?t$!s$&S5]O2O1S5^!t>@12Q1!%&R$5_!tC&`!tC:1Q!&}r+S5aO2S5bO1S5c!t/A1Q!wD$1S5d!t/&e!uL=1Q12Q!$HT0S5fO2S5gO1S5h!t9DsO1S5iO1S5j!t<&k!t<$g02D1S5lQ5bg02DOS5m!$Q+%O1S5n!vBC!x@%oO1S5p!s~&q!u<%5lQ5gQ!st0r!w8D{O1S5!ty$!zh'u!st%1!%/?4!s%~!s%f2u!wr/!s$~!s$2S5vO1S5w!w1@2!w-$x!w%&y!w%0!z'%:O1S5z!sy'!sU$|!yzC4N!sT%}!s~&~!xw&<O1S60!sdATO1S6!'#l%62!t_,:O1S63O1S64O3!~z<OO1S65!sd&6!sd+2tO1S67O1S68!&|-&!s$3!#]2@Z!#]2%X!#]28W!#]2$X!#]2I!&V|;p+03!&W#F!uv/ZQ!#7lA[Q5SO2Q!#796[Q!#6{E[Q5[O2Q!#5~6[Q5`O2Q!#586[Q5eO2Q!#4@6[Q5kO2Q!#3[6[Q5qO2Q!#3$6[Q!~b$!{87[Q!zz$!zX7[Q!z=$!z57[Q!yw$!yg4[Q!yQ$!yA?!so1\!w#=\!w#G\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#:\!w#A!}@A^!}@&\!}@9[!}@%\!}@J[!}@?`!}@R^!xv=_!xvG_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv:_!xvC!sm1`!vbG`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb:`!vb?!|XAb!|X&`!|X9_!|X%`!|XJ_!|X?d!|XRb!xYGc!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY:c!xYA!sk1d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;:d!v;=!{lAf!{l&d!{l9c!{l%d!{lJc!{l?h!{lRf!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2:g!x2?!si1h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv:h!uv;!{$Aj!{$&h!{$9g!{$%h!{$Jg!{$?l!{$Rj!wm=k!wm=k!wm=k!wm=k!wm=k!wm=k!wm=k!wm:k!wm=!sg1l!uY=l!uY=l!uY=l!uY=l!uY=l!uY=l!uY:l!uY9!zFAn!zF&l!zF9k!zF%l!zFJk!zF>40!zFRn!wP=o!wP=o!wP=o!wP=o!wP=o!wP=o!wP:o!wP;!se040!u<<40!u<<40!u<<40!u<<40!u<<40!u<940!u<7!yd@42!yd%40!yd9o!yd$!sD&!ydEo!yd?4!ydQ42!w3=3!w3=3!w3=3!w3=3!w3=3!w3:3!w39!sc14!tw=4!tw=4!tw=4!tw=4!tw:4!tw5!y&A6!y&&4!y&843!y&%4!y&I43!y&?8!y&R6!vn=7!vn=7!vn=7!vn=7!vn:7!vn7!sa18!tZ=8!tZ=8!tZ=8!tZ:8!tZ3!xHA:!xH&8!xH97!xH%8!xHJ7!xH?<!xHR:!vQ=;!vQ=;!vQ=;!vQ:;!vQ5!s_1<!t==<!t==<!t=:<!t=1!wfA>!wf&<!wf9;!wf%<!wfJ;!wf?@!wfR>!v4=?!v4=?!v4:?!v43!s]1@!sx=@!sx:@!sx/!w+AB!w+&@!w+9?!w+%@!w+J?!w+?D!w+RB!uo=C!uo:C!uo1!s[1D!s[:D!s[,!vJAF!vJ&D!vJ9C!vJ%D!vJJC!vJ?H!vJRF!uR:G!uR,g02Dm!$'B%!%T-32Q12Q5TO1S69O1S6:O!'iG-2S6;!sP$!&/$'!$%,76!$V\$!s$&S6<O1S6=O2O2g02FB!t^$p!$;T&+04Fp+03nO5g02GX!$qt$4G!$$r65s!s{,>O2S6?Q4o!ve&F!$Q=$2H`S6@!%F9+I!tC$IBS6A!v/$d!sA/3S6Bg02IeS6C!sY0S6DO2Q6DQ1xQ6AQ6B!y#A!%oc%4!%oc4xQ1=g02JBS6Eg02J`S6F!u#&L!v],1Q!#{-'6GO2S6Hf!~_$!'}+11!#{c&!s%/!#{u'j!w;/O1S6I!s51J!#z:%K!td%Q6C!tW/!uk$L!tA7!s+$!ss3!$0d%6N!ss'!uL/5<!u3?!$$/'k!u#1!t#%O!t#&P!sg4!uh/!+#N26Q!s]&Rn010!s#$20000!s401!s41!ww,!}ZE!%t>>4!%t>D1Q!y~$K=S6S!sx&KO1Q6G!z[$K_S6TQ32!s@2Q1HQ6G!s;,O2!w+,!sJ'S6UO3Q6H!zf$!sj-M!sj7M!$8m$!{/?S!{/&Q!v6$S6V!{23Q6Ef2Q42O2Q!y_5P!y_+WQ!y05P!y0&S6XQ6PQ!wqAS6Y!wt5Q!wtJP!wt?U!wt9S6Z!ww0!vi+N!wo,LCS6[g02LdS6\g02N2S6]!#4^%Pg02O>S6^p+04Rg02PHS6_Q1dQ1zQ1d!#4y$zQ1dQ5V!s9'!#3w&!s=$!t<%OO1Q1|Q1dO1O3!s$%g02PeS6`!s0$R2S6a!$_}$!sR%a!s0&g02SDS6b!s5,TjS6c!s5&O4g02VPS6dO4S6eO3S6fg02WZg02XhS6g!$_M6!s%X4sO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6!sb$tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71Q6>Q4oQ!uG/!s@%2O1S73O1S74O1S75O4S76Q1zQ!x8$Z6S77Q20g02[DS78Q6gQ!sT%9g02\6S7:Q1IO1O4S7;!s\%Q77Q42g02]DS7<Q75Q7:Q6GO1S7=O4S7>Q1|Q6\O1O3S7?O3S7@g02^6S7A!yI'Q!#:^-!x<$!s0'f8g02_FS7B!y12d!#:c$!{O,f0O3!zu$3!$O?4!%mF%2S7CO1S7D!$OB+7C!s>%E!$OE$g02_dS7F!$Ei17GQ36Q3a!s^&5QO!%c{+000S7HQ7F!$IN17IQ!&>4$1I!s7&J!se'O!se3KQ7!'y0$!sO%LQ2zQ!sU,N!sU3M!$Q</7F!$HZ17NQ3:!t|-P!sf3Of2!%wK$7PQ3!}Q%!%wH=!$Qu?zg02`US7QQ3z!$QoA!wc$8S7R!x'+f0!w{%1!s>$Sf0!x<&YO1O1!$RA$i2F7!%|+$!$RR$Fi2G!s7%28!s7$Gi2H!s7&9!s7$H!sN'I!s_&!sp%Ii2J!s7&!%|g$Ji2K!s7&!%qd$K!$SC-Q5M!z+-!%p~%KQ4tQ2XQ4oO1S7TO2S7UO2S7VO2g02a<S7W!s[-7VQ4l!#E$&I!s?,O2S7X!#6U+!sQ%O2S7Y!#EW$!sC3!tK/1\O2S7ZO2S7[O2S7\!tH%_S7]Q7XQ7Y!s+$\g02bHS7^!s4$XQ3fp-0Q7XO2O3Q4!%n:$d!t3$df!%qP$!$YJ$!$iD$2bnQ3!$gI%O1i2L1y!sJ$L!sP%S7_!}_7!$_[&!u\,Q7VQ7[g02cLS7`!tC&!s%/2r!tO/!s19!sJ$!t|$f!tk%d2S7a!ty+dUS7bQ2r!t|&4O2i2M1m!sc$Mi2N1n!s1$N!v`$MQ4yQ7UQ7ZQ!t^81K!t^E!sJ$!t^+Q!tY'Q7bQ1K!tT,!tO%!tJ&4t!$\a$Q7TQ1\g02e9!$]@%!u~&XQ2X!t>:4w!t8&2Xf0O1!t$&2!$co%5CO<OBOBS7cO<O6Q7DQ!#4x&Q7GQ7HQ7IQ7KQ7LQ!#3;1!%x%$!y`%d!%x++7Z!%x+'7[!#3=&S7e!s/'f!%x//7Z!&+U37g!%x2/!sk,!~D$4S7hQ7NQ7OQ7PQ7ef5!#46%i!&+[_!#4P@Q!$rr'6GO2S7j!#4V%S7k!%vc+!t$9!&4=-!%xw9|!tMG!&+H+0Q1:O1O3!&,:+7lO8S7m!&+TO32f0!uD&nQ1GQ47f2!#Qt+I!s3$32f!|M%MQ63O2S7o!#HX$!x7%p!w\-!&+j+1H!}w&\O!&Sq%7q!s8,f=!#7C$!%wc%!#6D$!#6l$!#71$!#6~-!#6s$!sJ-Ki2O!#6n%!sg%Oi2P!s7&!uf%P!#7#-O4O3O6O8Q1fQ3j!+7l$7rQ7r!#Fh&?Q7rO1S7sg02e^S7t!#?3%QQ1vQ2Wg02fdS7uQ!#E_$SQ!#EZUP!#EZ4Q6`O3Q!#EP'P!#EP'PO1Q!#EK$!s0$c!s0&O4Q6dO4S7vQ71O2Q6>O2O1Q4oO4g02gnS7wQ7rf0O2S7x!#WQ%dg02hPS7yf0O1Q7uQ7vQ75O2S7zO3O2i2Q2bs!x~$QO2eQ!#HH+Q6eQ76O4eQ6[Q6\Q6fQ7;Q7?f4!#Ac%7u!sI$9O2!s1'!#CT%2O3!so4;!so1!#CM'f0Q3!sf+5!sq,=O2!t]6>O4eg02iMS7{!sq%O2O6O6O6g02inS7|!sU/!#E#%6Q7@O3O4S7}eQ7}g02k;S7~!sf$!t,'QQ7vO3S80!s['>!s/'!#En'6!#EP,8!s'$2O3S83f0O4Q!tG+QQ7vQ83O4S84eQ84g02lOS85!#[}/TQ5RO2S86!$Nb<4TQ5SO2S87Q5WO3S88!sG6YO2S89!$;[1S8:!sQ6[O2S8;Q5^O3S8<!sG6`O2S8=Q5cO3S8>!sG6eO2S8?Q5hO3S8@!sG6kO2S8AQ5nO3S8B!sG6qO2S8CQ5rO3S8D!sG6uO2S8EQ5wO3S8F!sG6yO2S8GQ5|O3S8H!sG6~O2S8IQ60O3S8J!sG562O2S8KQ64O3S8L!sG66O2S8MQ68O3S8NQ3bO2S8OO2S8PO2S8QO2S8!x'$!wd$TO2S8UO2S8VO2S8WO2S8XO2S8YO2fiQ85Q88Q8Yfe!s1$:Q8Xfa!s1$<Q8Wf]!s1$>Q8VfY!s1$@Q8UfU!s1$BQ8TfQ!s1$DQ8SfM!s1$FQ8RfI!s1$HQ8QfE!s1$JQ8PfA!s1$LQ8Of=!s1$NQ3bf<Q1nO4!s$;!uv,!zJ$Q!#58'T!#58VQ!#58C!'8u'!s0$!#58$Q!#58'Q!#58+8ZQ71O2S8[!|&187!tu&8ZQ6gQ72O1S8\O2!sL29!sL,79O2S8]!sG2;!sG+g02ljS8^Q71Q7:Q5]O!tF$_!sz4=!sz,!sT,a!sT%`!sT4?!sT7f!sT%a!sT4A!t]/n8S8bQ8`!sY$!$dS%1S8cO2S8d!sa4C!t7-bQ8aQ!sO%e!sO4E!v2-:Q5vO1S8f!sL4G!sL1{O1S8g!sL4I!sL1<O1S8hO2S8i!sO2K!sO063O1S8j!su4M!sL17O1S8k!sL&3bO2!s$;S8leQ8leg02oFS8mQ8Z!z{%1zQ51Q1dg030TS8nO2S8oQ!%5&$8nQ4tQ71O4Q1zQ!s=/1MQ8\!s=55XQ79!s=6ZQ8_!s=6_Q8`!s=6dQ8a!s=6jQ8d!s=6pQ8e!s=6tQ8f!s=6xQ8g!s=6}Q8h!s=561Q8j!s=65Q8kO4Q1|Q8o!}w,!s$5S8pO3S8qeQ8qQ85Q1GQ2zQ32!$p~?!s%~!s%C6!z\$rO1!s$~1S8sO1S8tO2S8uO2S8v!{E$!#T]&5VO2S8wQ32Q5VQ!sM%xO2S8!&vZ&4h!v`$!#6S%5GO2S8zO2S8{!sn0!#6f$R!#3M$|!#U0+RO!#o[$1!ud$O1S8}O2S8~O2S90!#:b$91O2S92O2Q85Q2zQ8u!#]p5!'FU%S93O1S94!#]p+9!&D\$95!#OvG!#NS'!&KY-0p,1Sp+02XO!&KW-!#IdG!#IB-Q94Q!tVU!#Ov[!&S|J!#P%-!xO$96!&SyOS97!tr&4HQ32f1!sl$!#Mo4S98!&S^'!vlfO4Q85Q8yQ9!y/$8wQ8x!w$~!w$7!#Rk:!%4XD!#3t21Q!&{;,1O1S99O2Q3x!#b,,3~!&L<J3wQ3xg031b!xM&!%5t%UO2O3S9:!xLR;!&`c/99!&`c&!|r'Pf1!t&$S9<!xe9=f0Q2x!%'r$+02\!|T~!|Tu!&_%X!w<$!&Q?U9:Q4|Q!}7T>!&^50f0!&Pz&32Q9<!}F<?!#X:$99!wb$O2S9@!wlk!}T&{Q91Q85Q4hQ8z!x$Y!#7-'4j!%@n'+02:!y\~!y\~!y\W!%T8%iO2!ydR!#8$$5J!ydRA!yd4!tJ$2!#8'$5G!yc9Bf0Q4h!win!yY%90Q3b!yb$|Q8~!yYb!#`U-p+04Y!y[~!y[<!yXY!#e|-!#=dK}!yI+S9C!xmCQ1dQ7!#oZ$!s`$S9D!xV/!#tE'\O1f=O2!vW_O4!#U3,!#DV-g032ES9E!#T{%U!#T{VR!#T{CR!#T{'R!#T{'R!#T{'R!#T{+9FQ70O2S9G!#6J%GQ8tO!#h2&!#FZ&9EQ9FQ72O2S9H!sO&H!sO>3O2S9I!sO&I!|_$!sO94O2S9J!sO&J!x=%2!#Pf,S9KeQ9Keg033OS9LQ9FQ!#PO$4wQ1dO2S9MQ54!#pt%70Q8tO4S9NQ1zQ!s@02!s@&O!s@43Q5GO4S9P!s@44Q8}O4S9QQ1|Q9MO1S9R!#N$'9SO2S9TeQ9TQ85Q!#>|'1I!wL,!&UN'!s0$!wL%T!wL+TO1Q2Bf0O6S9U!uy&UQ1LQ69O1S9V!uv%W!zZ$!v[%!t2Z!'JC&O6S9X!t7&XQ1LQ8rO1S9Y!t7%Z!t7%S9[!t:_F!t5%\!t5&\Q!t,']!t,'^!t,^4n!t,%_!t,&_!t,+`!t,'a!#Mi%!s'$cO2!#Vh$4^S9d!t5,f0O2Q9We!#vb%85Q9[Q9!#kX$36<S9e!tW,!sR%Z!sR/^Q9bQ1dQ9e!tt,!sM%]!sM/!#uu$!sM%c!sM0`!sM'!#3&1d!#3,-7ZS9f!#3,%W!#3,VT!#3,C!w8D!#3,'g!zi%3S9h!wB&hQ!za%!z^99fQ9g!z9-3S9i!s_&i!w{&!s_@F!sZ%j!sZ&j!sZF!y3$3S9k!sZ&k!sZ1!#3[-leQ9leg038eS9m!w&&V!w&WS!w&D!&f+'!s0$!w&%S!w&+S!w&-n!#4022BQ9V!#[U$!s=0!&_G%9Y!sB6F!s=84n!s=%!#4o-oO2S9peQ9pQ85g03:4S9q!#p9%UQ9gQ54g03;BS9rQ1xg03<NQ!$8}$1LQ5\O1S9sO3S9tQ20O4S9uO4S9v!#@Z%!~9&?O2S9wQ1!'P^'9sO!&rj$S9x!#X35T!#X3&yO1S9zQ!#X3+y!s>%{!#V[~!#V[00!#QBMQ!'+z16>O2!#~:+!#ElI|!#Vc&!'2i%!&vC$!sq$!#Ef7}!#ZY/ZO3S9~!#@B^Q9zQ!w#J!&~;-!w3+4<Q!$'f`!'/lK!w319sO2O3!&z~O!w9&:0!#Zv+!&zS&!z`+!w96:1!#Z~/]O3S:!#DU-J!w?RO!s+$!$%E1!#5-+2WQ7uQ9g!#p~$:3!xz&!ty%Q:3!tz,O2eg03=ZS:4Q9gQ9tO2eQ1xp-0Q57Q!}w$Q9uO3S:5g03>eS:6!~H/4~!sJ07O4Q!so%:7O2!$Jt,101eQ9veQ1nO4g03?oS:8!so/!#Bz$!sr$O2S:9Q9uQ1|Q:9O1O3S::O4S:;eQ:;g03A>S:<p,2fxQ1Qg03BPS:=Q4sQ1zQ1xQ20!s/&42Q1|Q1x!si%>O3S:?!sA$?Q8nO1Q7wQ8n!$$/$1|!s<'!sS%@Q8pQ9SQ::p+04X!#8%PU!#8%4S:AQ6`!#8&+U!#8&'U!#8&'U!#8&'UO1O4S:BQ6dQ1!&I6%4VQ1pg03ChS:CQ7:Q6JO1S:DQ1zQ8nQ6g!'eY%!s4+!+uS':E!s<&8\!sE,4nO1S:F!s7-oO1S:G!s7-pO1S:H!s7-qO1S:I!s7-rO1S:J!s7&7!tK'79!s/'5!s/'=!s[,6k!tt/6l!s40m!s40n!s40o!s40p!s4+8e!s/'_!s/'`!s/'d!s/'f!s/'g!s/'k!s/'h!s/'j!s/'a!t6-{!tD0|!s40}!s40~!xd%!yZ$3!s$IS:K!sA=LQ1|g03E7S:M!#H[$74O1S:!#Ki&!#Kr'!#Ka'!#KP'9QQ!#>O4!#e-$8!%c'$:O!#>\<!sB8F!s=84n!s=9o!s=9p!s=9q!s=9r!s=9s!s=86h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9!v296!v296!v296!v296!v296!v2:t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=%!#Ex+!s$cS:!|W%rQ9tQ1|Q9r!#8c$QQ1|!#:D%9rO2O1S:R!sF'Q!#:_$!s%%8n!#Va$:SQ4wO2S:TQ8nO2S:UQ54Q!s4$!s/$SQ4wQ54!sV%!#GI$O4Q4oO4Q75O4Q1|Q:U!tJ%VO9S:WQ83Q3fQ51g03FCS:XQ3j!$9u$2S:Y!sz$!s9+Q!sU$O4S:ZO2Q1cQ:Yg03GRS:[Q1QQ!#;x$42Q:?Q:@g03HYS:\Q1m!#;@%!#H-$:AO2Q::O5Q!$;-&8Q:ZO3dQ43g03IkS:]Q16!$aV$!&Mh$1!$+0$6f2O1f1f0!$?Y&Q58f3f2O2!s/%1O2O3S:^!#Ac$!sI,!#pN$!s/$0O2!sc&6f3O1!sA$!$b'%S:_Q:^!sB&4O1!t$$!sB&g03JI!&98%3f0n20!#?n&12!s-%0i2R2b!$LW$Ri2S2b!'Sm$S!s+$NS:`Q!uM4:_pB112R!s+$S!s+$NS:af0Q1<Q1oQ1vQ1mO1S:b!$Q^&mO!%xo&58!sK%!uO$Q1<Q:bO2O3d!$Ff%DS:cf4f3!u&&!'bW/g03JmS:d!#Py%Y!#PyVVO!#?v5e!#P|1!sK$a!s0'!#?x$V!#?x'V!#?x$f!#Q#$:gg03L8S:hQ:WO1S:if!$y#&w!ui$xQ!,kk$3MBS:jg03NPQ8pg03O^O2S:kQ:!#jT$20O3S:l!$2Q%!$g^'!'2g5!v%%PgS:m!#De%WQ:gQ:WO4!$jy4!'4b%4!'4b4vQ7uQ!u5$R1S:n!u5&oO2O1g03S9S:pQ:g!sb$g03TFS:q!sJ&rO!&ZM&O!$n//!$lS/!wn+Z!wnWW!wn7s!wn2!'0{'!s0$!wn%W!wn+W!wn%t!wn&uQ!wa0!w05!%m\%S:v!w32Q!w-+XQ:u!w-:!%oU%4!%o7$S:w!w15uQ!v|%Q:pQ:u!sv&!vj9!$p=@!+E#%4!+Da$S:x!t:-6K!s@,O!$nqC!+D{>4!+D{%S:y!v//!xa1f0!x]3\!x]WYO!#[HBY!xZ+Y!xZ+Y!xZ+Y!#[H+:z!xWC^!uN'{!xW<ZQ:z!xW:\!wC&Z!wC&|!xW5z!xW/z!sv&!xW3!vS0]!vSWZ!|27}!vV2Z!vV+Z!vV+Z!vV+Z!|2%~!vY%;0Q:if1!vY51r!#:D$S;1!vb&_!s5%!#4H4!vb,[Q;0!vb:!'6s%4!'6U$S;3!vb+1!vb&;0!vb-;0!sS%!vb2!|3A!+G|%4!+G^$S;4!|34!+GxI4!+Gx>4a!v#%5O3S;6!|6@!x[+_!x[W\!|0D!'2#'!s0$!xX%\!xX+\!|0,;7Q:if3!xU86!uE%8!uT&b!s5%9!xU>^!uL&`!uLW]!uLD]!uL+]!uL+]!uL+]!uL-:!z':`!xw&^!xw&;!xw+4!z'':!z'/:!sS%!z'4!vJ47!v;%<!vJ&c!s5%=!vJ>_!vJ&a!vJW^!vJD^!vJ+^!vJ+^!vJ+^!vJ->!vJ:!'7t%4!'7V$S;?!vJ+5!vJ'>!vJ/>!sS%!vJ0!}MA!+M5%4!+Lo$S;@!}M4!+M1I4!+M1>!'X%$S;AO!%9zA!x@19!s\%BQ!s_3!x40b!x4&d!x4Wa!x4Da!x4+a!x4+a!x4+a!x4-C!x4:d!w&&b!w&&D!w&+8!x4'C!x4/C!sS%!x42!uh-c!uh&e!uhWb!uhDb!uh+b!uh+b!uh+b!uh-E!uh:!'7v%4!'7X$S;F!uh+!$X8&;E!uh/E!sS%!uh-!ztA!+P]%4!+P?$S;G!zt4!+PYI4d!zt?!+PYF!w[+e!w[&g!w[Wd!w[Dd!w[+d!w[+d!w[+d!w[-H!w[:h!vS&f!vS&I!vS+<!w[&!u7%h!u7We!u7De!u7+e!u7+e!u7+e!u7-J!y1/!t+$f!y11!uP3!'8J%4!'8+$S;K!uP+=Q1v!#h]$;L!sH,O3S;M!$yg+!su$!s[3!v,+i!v,Wf!v,Df!v,+f!v,+f!v,+f!v,-NQ:D!v,+N!u<&|Q:M!zw%!v2:!%pb%4!%pD$S;O!uU+>Q!v&%!%p^&!{E%e!|2$;MQ:`Q!#V:&6KQ;L!#V2%6J!#V216K!#V2';L!#V2/!|u'i!sM$JQ1ng03UOS;P!s7%O2dO3Q;LO3Q7BQ1=Q;L!sV$!u93l!u9&j!u9&!sC+f@f0!s?,O3i2T1b!x<$Tf1Q6Kf0O6!su5!+Xm%4!+XO$S;R!su+?!#3;%!+Xi&g03V2S;S!#40=!#oa&!'9S$S;T!#403!'9mI4jO1O1S;U!#43:o!#;K$V!#46<f@Q85!{,'!vC-!tW&j!tW1@!tW0rf@Q1tO2S;W!ta,i!ta%XO3S;Y!td01rfB!t^%Z!tm&n!s5%[!tm1S;\O2S;]O2f0!tk$!tF%;]g03VLS;!|h$lf@Q1~p+04gf8Q43O6Q85Q;YQ;\g03WnS;_!y4$W!}F0l!}FWi!}FDi!}F+i!}F+i!}F+i!}F-`g03XLS;aQ:L!vZ&b!}V$;Xf<Q1tO1S;c!|D$=Q;XO2O6Q;Y!{P'U!vd$cQ1=!#QV$!tm%!-K~$;dO!%<s$T!sd'UO2S;e!wB&;UQ;UO3eQ1rfA!tG&ff0O6i2U1A!}1$U!ws%f:f1g03YVS;gf1Q1~Q1~Q43f0O5O2i2V2Hr!t6$V!s+$0S;h!$6p&i2W3Hms!ss$W!~+%i2X4__rc!s4$X!sX$Wi2Y4Hinv!s4$Y!%1p$n211100001012!#c\%!sF$Di2Z3Hf!tA%Z!sSE[2H!-K=$[!sRC!{e&!sL&0!sL-122000i2\1e!u-$\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!uy%`i2a4Hsc!%;L$ai2b4Hsc!%<;$b!#@15!%LX7Q4!%LY+!%KV?!%JZ-ei2c3Hlo!s6$c!#3D$!%NC,NO1O2g03ZgS;iQ1x!%MT+OO!%MT%;jQ2!+$'+!yZ$xQ6C!vL%Q20O3!&h4&d!#i5$O1S;k!}{%!s@,1f0O3O1!se,!#i{$20!#ie';lQ;k!sF,!#jf$!sF,g03[!tC&!#ig8!uX$!%;e%!t}&;lpB1!s;$1122!$KI'!%P#$!$5x5!+0t&;mO1S;n!$5x+;m!s>%o!$Nl~!$Nl+!$1W?7j!$`h/S;p!$27&g03[d!swU3zQ7QQ3w!sw+qO6!$2BBS;!%>Q$HQ6Gf0O2S;s!xW'!&g^%3\H!#7o'!#7u&8S;t!wL+ZO1f;!$Ooa!$T-$DO!%0i$xQ20Q;jO3Q2q!$/L&x!#Iw@U!#<m%S!|J$!}'3f1!%V75R!%\A&!%V4C!t#,!#=TDR!#J^>W!#J^B!s-$TQ!}y&X!}g7F!}g/1Hf1f2O2S;u!}_&1Hf0f!&kv&!sU$!}W5vQ;u!sF,!}W6\e!}WSv!}W8Q!w%$!}W6Q!}W'wO1S;x!}W-w!s>%y!}W~!}W-!}&,!|iA5?!}b0!$Y:F;sQ1HQ5<f1!$;l0!v;+[O1f<O2S;z!|I_S;{!|L76X!|LOV!|L&T!|L<!|15!sV,!{{ES!{{?X!{{J!%<'%!%:P&RQ8ZO3S;|Q!%Yg&!%:J,7Q20Q!%Y5%=O4S;}!s@/g03]ES;~!%YT%!%Yx%<0!sd68hO4S<1Q!%;A+<2O3S<3O3S<4O3S<5Q!%Yp'R!%Yp/QO1!s0,f:Q!%Yk-!sB$!%Yk0R!%Yk/;xQ!{jV7RQ!%UO,[O!%UO'!yrY!%Te+Q!%S]%Q!%TB'Q!%TB:Q!}w$<6!$}s+!sc'S<7!#]N$!sC4[O2S<8O2Q7]Q<6Q<7!s+$8Q7^!s/$6!%Sz%<6!%SzA!%SS'!wB0!%SS/!tm$!%SS$Q!%ON%!w2NdQ7fQ7gQ!%N70!$IH'!s%/!#7_&!s%/zQ3ig03^7S<9g03^cS<:!$YF$_LS<;!s1%`!$^g$MO2S<<g03`^S<=Q1dQ4r!uu$!sY$Q!s9%!$A0&2!s6'BO!z]$>O3g03aGS<?!$Cx$3!%4G$!'/|'W!sw$!s+4!+I1$3O2f6!'0H&O4!s202!sV64!sV=O4f!t<2!s@%f6!sh06!sh1!sj%!t645!t6?O4S<@!+K#p8!+K#CZ!$qO+6=!$qO,S<A!%RlB!$~tWw!t>$yQ1dQ5!$rg+!u6;9O6O7S<B!tY~!tY$4`!tYD:!tY%C!v4~!v4%o!tYD;!tY%D!tY~!tY$19!tYD<!tY%E!tY[|!%#dGY!wj$DQ4Z!$Yd'S<F!$y4,7lO8!s$,!$UkEAi2d4__x!#:L$di2e4__x4!s4$ei2f4__x5!s4$fi2g4__x6!s4$g!s+$9i2h4__p!#=o$hi2i4__p!sr%ii2j4__p!sr%ji2k4__p!sr%kS<G!#6cEGf6Q1Hf1!}H%2S<!,'8+f6O2S<If8O2S<JQ1GQ<If:O2S<K!s3&<O2S<L!s3&>O2S<M!sd,5O2Q1Hf5!,-x$f6!t,%N!#:s%IQ32f6Q!%[`-!s+D!+TR0d!s+$e!s+$f!s+$g!s+$9!s+$h!s+$i!s+$j!s+$kS<Of0Q30Q38Q3<Q3EQ6;!%pG+!%o-'!%q5&!#^[$!&03+Jp!#ym$fHp+02Fp+02Np+02Rp!+=;%4[OA!#?#,!$ZXg!%\w+!%\o-7sQ!%\b'SQ1v!$Zu&F!$Zu$<P!%[2-Q!%Z{+Q!%Zv+9FQ75O2O3!#D`%!%Zm0RQ8Z!%Zm/;|Q7;Q<4f6!sp&8]!%HQ+!%Ze$S<Q!%Zh/!sj%;!sj0;}Q<3!+ZH$!sd&=!%Zc$8Z!%\U$<R!tV5;}!sj0<0Q<2!#CyY;rQ;tQ!#Jb`!#Z|'Q<RQ<QO3O1!u$3<0!u$1!#G8'Q;{Q1HQ8iQ!u_7<1O4eQ!%]B$;|!%]B&O6O6!%[x+!sO$!%\R'<5O3O4S<SeQ<SQ!%]<1SQ9FO3!sS&<1!s/'!#I/&;}Q82!#fK$S<T!%]-0SQ9FQ<TO4S<UeQ<UQ!%]%1V!%]%$<V!%]%=V!%]%$<W!%]%$<X!sG6YO2S<Y!%]%2<Z!sQ6[O2S<[!%]%$<\!sG6`O2S<]!%]%$<^!sG6eO2S<_!%]%$<`!sG6kO2S<a!%]%$<b!sG6qO2S<c!%]%$<d!sG6uO2S<e!%]%$<f!sG6yO2S<g!%]%$<h!sG6~O2S<i!%]%$<j!sG562O2S<k!%]%$<l!sG66O2S<m!%]%$<n!$zZ$<oO2S<pO2S<!u:$rO2S<sO2S<tO2S<!u,$vO2S<wO2S<xO2S<yO2fkQ85Q<XQ<yfg!s1$ZQ<xfc!s1$\Q<wf_!s1$^Q<vf[!s1$`Q<ufW!s1$bQ<tfS!s1$dQ<sfO!s1$fQ<rfK!s1$hQ<qfG!s1$jQ<pfC!s1$lQ<of?!s1$nQ3bf>!%]%I!zJ$Q7uQ9nQ71!%V32<W!sD,!%[H4!zA$!sb'9!sD4[!sb-!%[03<]!sD-!%Zx3<_!sD-!%Zh3<a!sD-!%ZK3<c!sD-!%Z@3<e!sD-!%Z83<g!sD-!%Z03<i!sD-h!sD4k!sD-!%Yu3<m!sD-!%YmG<zeQ<zeQ8mQ9n!zc%8pO3S<{eQ<{Q85Q!%R^$!%R=$!%Qz7T!#9W$!%Qz,TO!%6/%<!s'$~!{N%=0O2S=1!%Qm-!$t0L!%:[3Q!$uS~!$uS/!tI/97Q!%Ns1ZO!%Nsh=1Q!%Ns+!tjY;Q!%Jx2^!tka!tW[>Q9?f0Q!%Gc,^!vDh{Q=0Q!%Gc+!yS]!%Gc3<!vG~!vG>AQ!%DT5<!vJg!}'$!s/$|Q<}!vJb1H!#H0+Q1OO2!s5,p+04[!v[~!v[<!#MU1!#]==Q<9!#\X&;!s+$<!#\Q%4q!#\t$>O3Q!#\L9!#Y~D!#XmD!#W\D!#VKD!#U:D!#T%\!#U#8=O6Q!#Sa/9C!#SaR!#SY$!#SQ$!#SI$!#SA-!#S9$!#S1$!#S%$!#Ry$i2l4__p!#Sm$lS=2!xXH<HQ<JQ<KQ<LQ<MQ1Gf@Q<N!%Na$6Q8}!#Q~~!#Q~-!s+$lS=3!|E&I!|9,O2!#R>~[OB!};_O!%KG:Q9EQ9g!%Il$=4!%;r$=4!%IC:g!%Il$=5!sO&5!sO>3O2S=6!sO&6!%Il:g!%Il$=7!sO&7!%Il5=8eQ=8eQ9LQ9gQ9SO2S=9eQ=9Q!%H9:!$jVC!%H9&=:!tF&:!%@N%S=;!xR$!%H1<!t&F!%H1,=<!t/&<!%Es&==!t/%S=>!t2_!%H%$=?!t,&?!t,+@!t,'A!t,^!%H%%=B!t,&B!t,+C!t,'D!#C}%EO2S=FO2Q1dQ!%G|'V!%FZ%=;!%G%,=>Q=F!sM$e!tM,!sM%=!sM/AQ=EQ!%Gw-!sM+@!sM/D!%Gw2!sM+C!%GwCQ9fQ:!%FD'=!%RM%=G!%FDB:!%FD0=!%R]%=H!%EhB:!%FD'=!%Rh%=I!sZF!%FD%=!%Rs%=J!%FD;=KeQ=KeQ!%F?'X!$>l%:A!$>-$:B!$=\$=LQ9oO2S=MeQ=MQ85Q!%Cn'WQ:gQ9uO4S=N!#?F%9wQ!%By7!-3u%S=OO1S=P!u'&2XQ=!&Kq$=Q!#AeT|Q!%@S1!%jXb=PQ!tVJ!%@P?Q:0Q!%>&1_!th0!#bMg!xi,!#b0$:!%>#%=R!%>#0=R!%>#/Q:4!w|$!%=z,:5Q!%=g'!$w7$!%=Y%:!%=Y8=N!%=Y$Q!%=T'!s\%:O4S=SeQ=SQ!%=1+Q!%=+7!s/9!%=>&O3S=T!s,%UQ!%<u1ZQ:sQ6`Q:t!%;_/XQ1pQ!%;Z%QO1S=VQ:L!$Oc&Q:NQ:PQ:QQ!%'r,:VO9S=WQ<TQ3fQ!%&W3!s@$O4S=X!$39$:YQ!%&R1!tj%!%&M5s!%&M4=X!%&M$Q!$~c<!$k,+[!$I-VXO!$I-B!,#X'!s0$!#6$$X!#7l'X!$I-+=YQ:hQ=WO1S=Z!$~S7Q:jQ:kQ=ZO!$~?'=[Q!$vm0Q!$_n-YQ=YQ=!$Yc+!$xH/!#WJ$=YQ:n!tD&\!$Tt&=Y!sd%:q!s@&]O!$}XH:zQ!u20=[Q!$v4B!tm/!$ur7!te,!$ur&!t]:!$3Z5!$s0,0Q6Rp!$sJ'O!$3&C!,&y9;2O3S=^!$2|<f!${$3^!yoW[!yoD!,$B'!s0$!yo%[!yo+[!yo-_!w[4!uE+!#dB$`f1O2S=`O3S=a!wu<\Q=_!wu/!$7W,!'fq%4!'fS$S=b!y~5_!x7-=!$t/$!x75!vV&;7Q=Z!$yO,!u$+;1Q;5O!$k1<]!sa$!tq,!$wl,!$xx'7!tW-;7!s\%!tW2!y`7?!y`4!,$3I4!,$39;=O3S=c!y`@:dQ;>Q=Z!$v|,!v&,!$vs&!,gh$=d!v6>`!zI&b!zIW_!zID!,#$'!s0$!zI%_!zI+_!zI-e!yW:!'cp%4!'cR$S=f!w4+!$vs&=e!yW/e!sS%!w~4!vA2<!$qP@a!v5&c!v5W`!v5D!,#Y'!s0$!v5%`!v5+`!v5-g!zs0!$u:+!$vD&=g!us/g!u2%!us0!zq7F!zq4!,$0I4!,$0>!,Mo$S=hO!$v&C!wO,BQ!sV3!wO0!#6%&f!wOWc!wOD!,#U'!s0$!wO%c!wO+c!wO-i!z^:!'bb%4!'bD$S=j!vy+!$uy&=i!wi/i!sS%!wi2!uh-eQ;H!xc0!$s%+!$t1'H!#4X-H!s\%!sx-!xa7K!xa4!,#8I4!,#8>4k!$soNgQ;N!uQ0!$lI+!$r#0j!x\Wg!x\D!,#+'!s0$!x\%g!x\+g!x\-k!wy/kp+04h!w#1!u6%!$kO+!$qe$QO1S=lp!$kW,S=m!$qe2!s[2!uk+k!ukWh!ukD!,$2'!s0$!uk%h!uk+h!uk-nQ=V!uk+n!u<&!$qe8!$ks,>Q!uh%!$ks&!xy%!$qK$=m!$qK/RQ=l!$qK&QO!$qK1R!$qK'=l!%HW0=o!zT'!$qN$QQ1nQ!$qI%Q!$qI$=lO3S=p!$hz%=l!sT$!}a3!']{%4!']]$S=q!u:+!$qL%!']v&!wv$Tf1Q6R!$qG,!$p8,?!|Q&!$p8'!$q$?o!tF&!/Aa$S=r!}A4m!}AJlO1O1S=s!}D:51!}DA!$p}-!ut/!tT&!'`m1!$p}/;WQ;dO3S=t!tH0!$p[&50!#8I$u!tK1S=vO2S=w!$p[1=wQ!$pV$n!$pV'i!$pV,=tQ=vQ!$pQ7n!|2Wk!|2D!,,`'!s0$!|2%k!|2+k!|2-xQ!$pA&dQ!$p:+dO2S=yO6Q=t!zA's!x&$c!$p=1m!#6J$!yw%!sd&=s!{q&!s\$=sO3eQ!$p,$!{f$UQ!$oK+!s7$!$oD%!s+$!$o<%!s+$Y!$n3GZ!sLH!$o#c!tl$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!$cn+Q!';#&=z!ut+DQ6W!s3-!$nwJ20!$nwWm3Hh!#oT$mf0O1n200212T!uR%2!u[$!s'$i2n2b!uZ%n!s+$Ti2o2F!-Sf$o!}v$2;Q6BO1Q6U!td$x!xP$!$^0$Ef0Q!}O$3f0!xr$x!$pz%!}d%!s9,2!sN&2n01!tU%!$]g$!t@$!sw/Q6U!sx&!$_1LQ!#4D%O!v&$!vc3f1!'@-5NO!$qX$!$hr5N!$hrK!wT5O!#5TIN!#?o>S!$`'J@!st&!'I+&Q!'LG&!s>13Q6LO2!ur,M!sU'!'L@$!sX/!v5&!%7`AT!w6&R!w69!vs-=z!$lXHR!vVJQ!vV?V!#CGC1!uc0!$wL%3S={!$BD%80!$c_,7Q42Q78Q79!$c7,=|!sE0!$cV2=}!#`$'3S=~O3S>0!$c2+Q!$c2/PO1!s0,f9!$c2/!sB$!$c20Q!$c20nQ!$vOU!$c20Z!$c2lP!$c23P!$c2:PO1O2S>!'G},!sc'S>!#R=%!sC4[O2S>3!$c2$>1Q>2!s+$3Q7^!s/$1!$c2%>1!$c2J!wB0!$c2/P!$c25!w2M!$c2A!t5$!$p?Tq!$V4+!'04P!yV$f0!{L%>4Q!'/[B]O!'/[%>5!s8,!'/[$Z!'/[Z!s+$!$QLYRQ!$QL$8[!$QAA<R!$Q99QQ7v!$Q9/80Q=|Q=~f5!$N@+!',w%!','%7v!$QD,>6!$NX1!sw$=|!sw1!~T+f!%n$&7zQ>6!$R#/!s_%}!$NZ+80!$NZ&!''P1!$NV'>0O3O4S>7eQ>7!$NV%;!#4/&=!$pm&=|Q81O3S>8O3S>9!$NA0RQ8ZQ>9O4S>:eQ>:Q!$NA1U!$NA$>;!$NA=U!$NA$><!$NA$>=!sG6YO2S>>!$NA2>?!sQ6!~'$@!$NA$>A!sG6`O2S>B!$NA$>C!sG6eO2S>D!$NA$>E!sG6kO2S>F!$NA$>G!sG6qO2S>H!$NA$>I!sG6uO2S>J!$NA$>K!sG6yO2S>L!$NA$>M!sG6~O2S>N!$NA$>O!sG562O2S>P!$NA$>Q!sG66O2S>R!$NA$>S!$$r$>TO2S>UO2S>VO2S>WO2S>XO2S>!wH$ZO2S>!w#$\O2S>]O2S>^O2fjQ85Q>=Q>^ff!s1$?Q>]fb!s1$AQ>\f^!s1$CQ>[fZ!s1$EQ>ZfV!s1$GQ>YfR!s1$IQ>XfN!s1$KQ>WfJ!s1$MQ>VfF!s1$OQ>UfB!s1$QQ>Tf>!s1$SQ3bf=!$NAI!zJ$Q<P!zI1>!#YM&9F!$N95!z9$!sD&!$N94>@!sb-!$N93>B!sD-!$N93>D!sD-!$N93>F!sD-!$N93>H!sD-!$N93>J!sD-!$N93>L!sD-!$N93>N!sD-!$N93>P!sD-!$N93>R!sD-!$N9G>_eQ>_!$N9$F!z[%8pO3S>`eQ>`Q!$N9FS!#6L$a!#=o+S!$N9&>!{>$c!{F&dO2S>e!&y$@!%$i$2S>fO1S>g!$'x+>!'-k$>h!$Do[!$'x+!&b?b>gQ!tVV!$Nu4!tVb!$Nu'>!'7u$wQ8x!tj[!$Nu4]!vC~!vC>!$Nu4]!vDh{Q>dQ!$Nu'!tkY!$Nu8;!vG~!vG>!$Nu7;!vJg!}g$!s/$aQ>b!vJb!#EE-p+04Z!vL~!vL=!#Hkb!&knH>4Q!&kd9]!&kd}Q9EQ9n!$GC$>!&]G%>i!$Fr:n!$GC$>!&]<%>j!sO>3O2S>!&]1%>k!$GC:n!$GC$>l!sO&l!$GC5>meQ>m!$GC$n!$GC$>neQ>nQ!$GC:!&KmC!$GC&>o!tF&o!$GC&>p!wD$!$GC<!t&F!$GC,>q!t/&q!$E5&>!0w-$2S>s!t2_!$GC$>t!t,&t!t,+u!t,'v!t,^!$GC%>w!t,&w!t,+!0g,%S>y!#=/%zO2S>{!$GC1U!$E~%>p!$FM,>sQ>{Q!$GC-!sM+r!sM/vQ>zQ!$GC-!sM+u!sM/y!$GC2!sM+x!$GCG=L!$GC&>|!u]&|!$GCB=L!$GC/>}!s_&}!$FgB=L!$GC&>~!sZ&~!sZF!$GC%?0!sZ%?0!$GC;?1eQ?1eQ9mQ9g!$F}$?2eQ?!&k`$!$F}&VQ=L!$F}$?3!$F}A!/V>%S?4O1S?5!#B'+?4!s>%6!$F}e!$__b?5Q!tVJ!$F}R!$fn0!$F}w=L!$F}$?7Q6>O2S?8!$G$'?7!$G$3=L!$G$;!xD$!$G$&!s1%!$G$3?3!$G$2!s\%:O4S?9eQ?9!$G$:42Q:>O3S?:!$FW2YQ:eQ6`Q:f!$FW/W!$FW,MO1S?;Q!&Vm'!&[3,!&Z~4!&Zv'!&Zn'!&Zf'!&Z^'!&ZVF6gQ6jO1Q!&WM=?<!$H8D?=Q>9!$H87!s@$O4S?>!$H8:!vK%!$H85e!$H84?>!$H8G:uQ:hQ?=O1S??!$Fb>??O!$Fb'?@Q!&AZB?=!$Ds+!&A@8n!tD&A!$%q&!&AH'q!s@&BO!$FbH=YQ!u20?@!$HQC!tm/!$HQ7!te,!$HI&!t]:!#n{5!$G\/6Np!&>j'O!#n1CY!#n1/!$Hx0!u{1!$FT-;0!uw4!$G70!uw0[!sV$!uw,!$Ha/!uw%;0!uw-!&<k&!uw4!wE'_Q??!$DJ,?@!uO&;1Q=`O!$9Z<\!sa$!tW,!$E{,!$DJ&=_!wP/!$E{%!tW2!$6t6;!wH4^!wHJ]!$DJ99!#rJ4S?CO!$DJ2:Q??!$DJ,!v&,8Q!&8gA;>!w[0!$F\+!&:C'>!w[/!&6w%!v&4!tE2<Q!$E]A=e!wI0!$Cm+!$@x'e!wI/!$Cm%!tE0!wG7D!wG4b!wGJa!#vt>ff1O2S?D!wS7E!|'1!u|/BQ!sY3!u|0cQ;E!wC0!$C-+!&6-'E!wC/!&3D%!u|2!$Au/=i!vv0!$@,+!$?3&=i!vv/!$@,%!sx-!vt7I!vt4f!vtJe!vt?j!vt%F!vt7GO!$?97fQ;J!vQ0!$@v+!#dj&;N!vQ/!&,]%!uW0!s`%!$?s+!$=c$MO1S?Hp!&,F,S?I!$=c2!s[27uQ=kQ?;O!$>z1!$<5:!$>J+>Q!t:%!$>w&!ux%!$<5$?I!$<5/NQ?H!$<5&M!$<52N!$<5'?H!&-Z=M!$<2,M!$<2$?H!&-U'?H!sQ$!tr%!$;=+!$;m%!$;<&!v$$Tf1Q6N!$;m-!$>Y+?!y3&!&'N'!$;m4!$9},!ya'!+slA;d!yU5!$9n2!#:A-!&,:/!uB-!t<&!&-k1!$;;3UO3S?J!$;;2!&-S2S?KO2S?L!$;/1?L!$;/%mf@Q1!1LG'}O3S?M!y0$!$;=,?JQ?K!$;=8m!$;=VjO!$;=Bj!#S1'j!#S1'j!#S1'j!$;=+?NQ;aQ?<!&'B$?O!{E$;UQ;cQ;eO6Q?J!&+T&d!wl$c!$;=$=s!y;'Q=y!v['d!x0$!$;%1!v}$f:f1Q;gf1Q?M!&'~-!si$!&'x&?P!#RT&!sa$!$;S~!$;S~!$;S9i2p2L!s|%p!$9=&={O1Q!+RV'!+Ol&!+Qe/!s;+1HQ5<!$'[/6XO3Q=zQ!+R?1R!sX7!00t%!$4t>X!#Lu%V!|E$!}r-!$4t'!%q78V!#8nIU!#8n>Z!$4ZE!#py/!vG%!%qE0UQ9gO3S?Q!$4d+!$4N'!%ph-42!%ph-?R!$4R,?SO3S?TO3S?U!$4W+U!$4W/T!$0;'TO1f=!$4W/!sB$!$4W0U!$4W-S?V!%7yY!$4Z0^!$4ZbS?W!$4]+T!$3x&?X!$4`+T!$4`-!%DS2!sT%YO2S?Z!sF8[O2S?!s'$\Q7]Q<|Q?Y!s+$[Q7^Q<|!sX$!%p`$|!$4TJ!w?0!$4T/T!$4T3S?]!w/O!$4Ww!']hF?!%d<&?^!$5+Z32f0!$H+$?_!$5%CaO!$5%%?`!s8,!$5%$^!$5%~!$5%:VQ1vQ?8!%_<?=L!%_<3S?ae!~W1Q76O4S?b!$46&?QQ=|Q?Tf9!$5//9g!$5/'9g!$5/,?c!$5/1!sz$=|O4eS?d!sz,<0Q?Sf4!sz45O2S?eQ!sm9<0!sm$f!sm,!#3{+!+<'$?e!so&8hO2S?g!$7[/!sj$?R!$6%+?!ux$h!%]^4!'=2&!$6-$?UO3O4S?ieQ?i!%]^2VQ=LO3S?j!sV&?R!#6$+>8O3S?kO3S?l!$6>0VQ=LQ?lO4S?meQ?mQ!$6>1Y!$6>$?n!$6>=Y!$6>$?o!$6>$?p!sG6YO2S?q!$6>2?r!sQ6[O2S?s!$6>$?t!sG6`O2S?u!$6>$?v!sG6eO2S?w!$6>$?x!sG6kO2S?y!$6>$?z!sG6qO2S?{!$6>$?|!sG6uO2S?}!$6>$?~!sG6yO2S@0!$6>$@1!sG6~O2S@!+x9$S@!vr662O2S@4!$6>$@5!sG66O2S@6!$6>$@7!#om$@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2fnQ85Q?pQ@B!$6I$?rQ@A!$6I$?tQ@@!$6I$?vQ@?!$6I$?xQ@>!$6I$?zQ@=!$6I$?|Q@<!$6I$?~Q@;!$6I$@1Q@:!$6I$@3Q@9!$6I$@5Q@8!$6I$!u3$fA!$6>I!zJ$Q=R!zI1?o!#HU%:g!$6>5!z9$!sD&!$6>4?s!sb-!$6>3?u!sD-!$6>3?w!sD-!$6>3?y!sD-!$6>3?{!sD-!$6>3?}!sD-!$6>3@!'&l+!$6>5@2!sD-!$6>3@4!sD-!$6>3@6!sD-!$6>G@CeQ@CeQ8m!'+'%Y!$6>$@DeS@EQ@DQ!$6AF!/gI$@F!#?_+W!$6A&@GO2S@H!{I&IO2S@JO2S@KQ!$6D=!,qu$2S@LO1S@M!#s?+@L!s>%N!$6De!$3#b@MQ!tVV97Q98Q:!$&iaS@O!w_$yQ@!}S$!$6:$!t`Z!$6:4a!v9~!v9>!$6:4!tWbO4S@P!v>${Q@IQ!$6='!tnY!$6=8?!vJ~!vJ>!$6=7?!vMeQQ85Q!}f$!s/$FQ@G!vMb!#F\-p+04!%cMaS@R!t_Z!#JWW!#J&,!$6CH?_!$6C:a!$6C~9EQ:u!$6C$@!/`T%@S!$5r9:u!$6C$@T!sO&T!sO>3O2S@!'v&%@U!$6C9:u!$6C$@V!sO&V!$6C5@WeQ@WeQ9LQ:u!$6C$@XeQ@XQ!$6C:!'7lC!$6C&@Y!tF&Y!$6C&@!'vZ%!s|$!t&Z!$6C,@[!t/&[!$45&@\!t/%S@]!t2_!$6C$@^!t,&^!t,+_!t,'`!t,^!$6C%@a!t,&a!t,+b!t,'!$LL%@dO2S@e!$6C1Y!$4~%@!'w2-@]Q@eQ!$6C-!sM+\!sM/`Q@dQ!$6C-!sM+_!sM/c!$6C2!sM+b!%V`Hz!$6C&@f!u]&f!%V`Cz!$6C/@g!s_&g!%V+Cz!$6C&@!'w;%@h!sZF!$6C%@!$@m%@i!$6C;@jeQ@jeQ9mQ=Y!$6C$@keS@lQ@kQ!$6F-ZQ:z!$6F$@m!$6FA!0^{%S@nO1S@o!#B,,n!s>%p!$6Fe_!#;NboQ!tVJ!$6FRbO!$6F~!%VE$z!$6F$@q!%VE0@q!%VE4z!$6C;!'Du$!%VE&z!$6C7@m!$6C2!s\%:O4S@reS@sQ@r!$6F>?O3S@t!$6F2]Q:}Q6`Q:~!$6F/[!$6F,OO1S@uQ!$4eF@vQ?l!$4e7!s@$O4S@w!$4e:!tj%!$4e5}!$4e%S@x!$4h,@w!$4hG=_Q:hQ@vO1S@y!$4h>@yO!$4h'@zQ!%MfB@v!$-O6!%ML,:n!tD&{O!$-W1:q!s@&|O!$4hH;7Q!u20@zQ!'Dr0!tm0]!sV$!tm,!'FP/!#}J%7Q!te,!%Mb&!t]:!$0FCPp!$0F-!$/S1!u:,>!u:4!%MZ0Q!$/N3!u:/?!u:5>!u:/!$/N%!u:4!xt'eQ@y!$4',@z!#S?%;1Q=dO3S@}!$/c@!x]/!$/c+!$4-'e!tZ-!$/c&!tZ2!$/eC!vf$!$/e'!$-f1:dQ;CQ@y!$3;,!u:,8Q=hO3S@~!$-y@!vn/!$-y+!$3>'E!vn/!$-y%!u:4!tH2!'FR&!-&^%SA0!tQ<dQ=i!ve0!$/R+!$3J'i!ve/!$/R%!tQ0!$/TC!vc$!$/T'!$-U1!u10BQ?FO3SA1!u$<gQ;N!vS0!$-{+!$2N'N!vS/!$-{%!u$2!sx-hQ=k!sx0!$-^+!$2N'k!uz/!$-^%!sx-!ux7Q!ux4j!$'kAXO!$:Y4[!$265A2!$268jQ;`!u?0!$+$+!$26&?!v9/?!$+;%!u?0!$,x2!$26$OO1SA3p!$-$,SA4!$261!s[37uQ=xQ@u!vV+!'7M&!$26&SA5!tE2!%Cl+>Q!t=%!%Cl&!$29-A4!$29/PQA3!$29&O!$292P!$29'A3!$29=O!$29,O!$29$A3!$29'A!-kk$!tr$!to&p+05!/Er%4!/ET$SA6!u4+!$2S%!/Em&!vE$TSA7f1Q6Pf!'9f650!ss&n!ss&8!ss+?!yU&n!vK'!%G_>5!,y>%5!,xx$SA9!zE35!,y:I4oO1O1SA:O!%G_9!,y=9SA;!$3M6!v</!uG&!/I+1!$3M2!tW+n!tW%<O3SA=Q!%Gq7!/I25SA>O2SA?O2SA@!$3h/A?!$3h$51f@Q!$3Z$l!$3Z,A=QA>!$3Z751!$3ZVn!$3ZCn!#PH'n!#PH'n!#PH'n!$3Z'Q!$3L%A<!%Gn+A<O2O6QA=!zj':!x6$c!%Gk050!%Gk5A:!|<&!s\$A:!$3h3!$3>$SAAO!$3A~!$3A~!$3ACq2L!v3%q!{o%!$28,S!$2j$!#z7&!$/`-<3O3SAB!$/-Z?VQ?WQ!$,%8?ZQ?\Q!$'&lQ<GQ!&b#eaO1fKp+02Ip+02Qp!00&&]p+04^!&b#{?aeQ!$$H2<3Q!$#^1<2Q!$#%-!&]V+!$'f$?gQ?e!#~v4!&]U$!#~kDABO3O4SACeQAC!#~k%!#~['<1Q?kO3SAD!#~M5ADO4SAEeQAEQ!#qu-@KQ!#mH-!#j3-!#fp8!#e:Z=2Q!&<e3aO!&<ed!x|B!&<em!#c+&!#by%!#Yo$!#S\B=TO3SAF!#S\Q=V!#STGAGQAD!#ST7!s@$O4SAH!#ST:!tb%!#S8/AH!#S8MAGO1SAI!#S8>AI!#S8+AJ!#S8CAG!#S8D!tD%K!#S85!s@%LO!#S8K!u20AJ!#S8C!tm-!#S88!te,!#S8&!t]:!#S8CRp!#S8I!u:3!#S8B!u:/!#S87!u:-!#S8%!u:4!xt'eQAI!#S8,AJQ!#S&B!xO/!#S&7!xG-!#S&%!tL2!#S&C!vX$!#S&@AI!#S&,AJQ!#RtB!vR/!#Rt7!vR-!#Rt%!u+4!t:'!#R]B!v@/!#R]7!v@-!#R]%!t:0!#R]C!v>$!#R]=AJQ!#ROB!v-/!#RO7!v--!#RO%!tr2!#RO2!sx/!#RO7!ul-!#RO%!sx-!#ROC!uj$!#RO'!#Qh?!tX/!#Qh7!tX,!#Qh&!tX0!x$%!#Q3-!%pk$!#Q`+M!#Q`G!%r#%!#QK?!t$%!#QK7MQ=oQ!%p]-!#OU$!%ot-!#O;0!vA$!#O;=!#Ny0R!#Ny/!#MzF!t-$!#Mz'A@f0Q!#I@~!#I@~!#I@D!sp$qf!%hO>!sO$!%hI%!sU$p!sU$1!sT$12!sT&12\1112N!sN'21!%gT%HQ20O2!%jv+i2r3Fn!%i5$r!spL!$V#?!0|9%4!0|984!0|9$4!0|9I4!0|9>4!0|9Cei2s4C18!vU%si2t3Ww!']~$ti2u3P2!'1<$ui2v3P2!&]2$v!x9+0!x_9i2w3P2!'1h$w!xf7!sS1x3P2!#N]$x!yaCi2y3P2!u5%y!sSEz3P1!$OS$z!sSE{3P2!+G?${!sSE|3P!$,W%|!sSE}3P2!s3%}!sSE~3P1!&aZ$~!sSD302P!sR$30!w,D312P!vW$31!sRE22P!vV$!,te&!sR9!|/$332UWpB2133i343UPV!s3$4i353UHD!s3$5i362UI!s2$6i374UPV2!s4$7i384UHD!s4%8i392UO!s2$9i3:4UPB1!s4$:i3;4UST8!s4$;i3<4UST!sB%<i3=3US!s3%=i3>3US!sN%>i3?3MZm!s3$?i3@1!}X$3@i3A3MH!s>%A!s9'B3MP!s9%B!s9'C3MW!s9%C!s9'D3_H!w:%Di3E3HGR!s3$Ei3F3_H!vT%F!w$EG3_H!yW$3G!sSEH3_H!}2$3H!sSEI3_H!}2$3I!sSC!~#D3J3_H!~a$3J!sSEK3_H!~#$3K!sSEL3_H!zN%L!sSEM3_H!}R$3M!uwEN3_H!s3$3N!sSEO2_H!sR$O!{PEP3Hfl!xv$Pi3Q4RODP!s4$Qi3R4RODS!s4$R!s:%!s2%i3S3HIN!t0$Si3T4HOUT!s4$T!ulEU5Hstrm!sU$U!uAEV3HPB!sS$V!sSEW3HHD!sS$W!sSEX3HPV!sS$X!sSEY2HW!sR$Y!sREZ2HS!sR$Z!sRE[3Hsp!sS$[!sS=i3\2RF!wB$\i3]2Ch!s2$]i3^2Cp!s2$^i3_2Cw!s2$_i3`3Hol!s}$`i3a3Hao!s3$a!weEb4Eout!sT$b!sTEc3Ein!sS$c!ubEd2Lh!sR$d!sREe2L!v5%e!sREf2Lw!sR$f!{TEg4HGO!#6-$gi3h3HR!s3%hi3i2HC!sm$i!s+$Ki3j2MF!s2$j!tSC!sL$L!sLH!~JFk3HR!tY%k!sSC!wiC!sl$N!sLHO!x]El2Zs!sR$l!sxH]!v/H^!sLH_!xJC!v{%i3m2MP!s2$m!w/En2M!}`%n!tRH!#6xEo3Hpb!sS$o!syHO!syEp3Har!sS$p!sSEq3Hsc!sS$q!sS'1!{s<r4El!,~b$3ri3s3Eh!s3%s!xxEt3Ew!sS%t!sS=i3u3HS!#<'$ui3v3HRZ!s3$!#H;D3w2H!#8E$!#H:'10!u>;x3Hlk!sS$xi3y3HRG!s3$yi3z3HDI!s3$zi3{1X!s1${!t2$Mi3|2m!#<n$|i3}4reg!uH%}o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma ret0_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x6cc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_slow + 0x918)) : word) m s6u_rom)
    /\ getr R 10 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 3%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds.
  ex1. split; [exact Hms|]. repeat split; reg1 HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation ltail_st := DeflSlow6_2_free.ltail_st.

Lemma ltail_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x698)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_slow + 0x6b8)) : word) M s6u_rom)
    /\ DI m1 M (ltail_st X)
    /\ HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hs0 Hl1 Hsl. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  run_open 12%nat [false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37)] NoPins
    [(35%nat, 65537); (36%nat, 65537); (37%nat, 2 ^ 63)]
    [ds_strstart X; ds_lookahead X; strm] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  clear_aparts.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KStrstart; KLookahead].
  ex2. split; [exact Hms|].
  split; [eq_DI; unfold ltail_st; st_close idtac|].
  split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation avail_pc := DeflSlow6_6_free.avail_pc.

Lemma avo_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_slow + 0x6b8)) : word) m s6u_rom) (mkst R (avail_pc X ((waddr! (AddrU.f_deflate_slow + 0x918)) : word) ((waddr! (AddrU.f_deflate_slow + 0xb8)) : word)) m s6u_rom)
    /\ HREGS R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hav. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as Z32.
  unfold avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run_gen (HPINS ++ [(10, EVar 35%nat)]) 8%nat [false; false] [RVal (ELit 0)] NoPins [(35%nat, 2 ^ 63)] [strm] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run_gen (HPINS ++ [(10, EVar 35%nat)]) 8%nat [false; true] [RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)]
      [strm; cs_avail_out (ds_strm X)] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
