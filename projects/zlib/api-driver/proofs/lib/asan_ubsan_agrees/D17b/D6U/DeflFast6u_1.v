(*                SPEED edition (             ,           ) of this       text: proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): its line-leading runs leave symex's five side-condition asserts open, each closed in its own sentence (last goal first) by symex's own tactic and run_gen's tail, the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the loop-head blocks.
   The cfg [dfCu] (block boundaries of deflate_fast at f_deflate_fast, size 0x7a8), the callee-saved register
   invariant [HREGS], and one lemma per straight-line block: the lookahead test, the return from fill_window, the
   need_more return, INSERT_STRING, the hash_head / MAX_DIST test, the match_length test and the return from
   longest_match. Same kit and style as DeflSlow6u_1 .. _2 (deflate_slow's walk); INSERT_STRING is the same code. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflFast6u_M.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflFast6u_1 () := KReplay.lz_vm "#%#&C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!sue!t|$Fast6u_M=DFAST_FRAME6u!t'r:!t''6uC<!t$o13FXG4Walk5HREGS!xZ25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!{9>Z01C!y5x<ds_lookahead!tk<3mul!tl@2!tly9ds_w_sizeC9!t-Z2E17BitsLib2BR!yhe6Segs6u8s6u_segs!|^pFd!vfy>ds_lit_buf!vk$!u&oRZ!xj~indow!t-y7ds_prev!t+}!|a$!t+|strm!#3o72eq!#9e-!}d60!#3R|hash!}g$!ti:x00I8!tKZ6CatSim6msteps00C!so[8PropExec4mkstK!#=SC!#>h,!uC-4True!#7>]!#3Y27s6u_rom!#::z8fillr_pc!vVfgetr!#79^:SymEx2Expr2zw!#AR;4bool00!t8_9!t8%Tac6reg_inK!t;<list!#Cw-!sF81K!t{A2!#:Hf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#3Nk9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#FK7notK!#L@B2!vDf5cell!xyi8p!#?6%!u/<3na!~_?!sE$!#HVl6ZIface7arr_len!s~xge!#3Kh6p!#Ab$!srjhea!{_aZ!#53&z!#53q6p_strm!tkh9zsl_input!#R#iBlkApi6u:zsl_outA!#S%f!#IA+6RZmisc!syo3CST!usr5rod!unq3GDo!#RY<sub!#5Y75proj!#D+e:TreesRod6uAtrees_rod_clear!#XPk!vZ';got6u!t'%!uK=2!#49r3arr!#K9x8cs!|p&!x-<ad!#W~<6of_natC!#:h;length!u2y:cs_out_!#Q:{<cs_avail_out!x]86eq_ind!|[o<region_facts!w\=pow!#^I=t!#6~g6zp!#Glc!sr'5zp_in!sq`!~F'@!#D#$!~E$apart!#3Jo3R!#3<f!sw-9trod_ok6u!ww34Znat5Nat2Z9is_nonneg!xD<>pow_po!sN'I!#SY<!#dS<:pow!sf&!#TA72eq01!#P\;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v{$!#lK=!#PB$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Ut=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#W<A1!sxA=!sx0C!zN<4find!vDE!vgF7!#aV8or!#[4`!#6c'5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@DeflSlow6_1_free6wf_lbs!#3l?3!sD@!|SF5!u&k2!u&$4hide!syq6hidd!#SO]!#@\59dsh_flush!s|o8!#>@%i!|x6;ZifyClasses;rew_iff_rev!#CF2Peano2lt!siB5mkrelI!#Wy?0!#=o=6inj_lt!#6?H5!#Go;3fs!#EX,5Lists7ListDef3nth!#9m<prod!~r^!y?+!#Lq%!y?$3ZRFK!t@A1!uA=sndC!#mI?;bv_unsigned!#O#q6zrh_S8!#L?<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!~6<4lxor!$0P?3!#?9twsz!u\e4DS6u>ds6u!$3-,!#B&]!#m-%4cell!vM<8eqb_spec!#9N;7reflect!#Oo=3eqb!#8T;4andb!sa=lt!sC=8lt!tkB8BoolSpec00K!#;{96Forall02I!vj_!#{b$8sidecond!#HJ`!st+c_deno!#Yn_!#}L+3mkE!#<z<app!t5i6NoVa!#so]!|S83dfF!|P\!#`i??ds_dyn_ltree_fc!t4~yn_d!t4'!x@iF0'K!zto5!st_!$,`,4e!#U9$!tjo1K!$KZ?5Instr;branch_!sX$2!uDp!tNU5!#7De<cell_read_a!#hH88!#hH$_!#Vk69SatDivModCZ_mod!#a$%!#a/'!#KQF1!#6};9mod_small!#MQA9and_morph!sOB6eq_if!$%_88!#N}$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#O{Dapp!$7md3rd!#j1_!$7l-ed!$+~C1!$U6:?!s<26BvBase=bytes_le_to_Z!#<8B1!#;Be9scs!#;Cn=!tj%_of_rev!#ii73and01!#3:o3!stp8!v%i7pins_okI!tjo0!#^5D4!{Gkvv!v#i8vb_goal!$<'l;LmatchModel8wb_range!t+yp!t+'!vsi3vf1!vtjf!vt'!zlirg!su$!#Hle6!#|?$00K!srm!#5Bf7flat_ok!sqf6sok!spb!x8-!wA&!x8j;symex!#ps$C;!sxZ!#UJ0!$Mp/dfCu!xHf9sym!$ey%1!z3gsentry00I!tip!#Pnf3run!xIj!uZ$!ti%!$X>=N00!#fn@5bv_eq!|agregs!|ak_reg!#4|jchang!$K2`!st-sr_pi!$N^`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Dyd!vF+_log!{+A4BvWf!$/|9x01!$\Dz9HREGS_via!#P6;tra!yDh6s!$L?c!{+,:!$[T$_!$Ce:6eq_sym!$3,<eqb_neq!$+_E!$%b85Fals!$5C>6ltb_ge!#UWS!#~J6!$4h:2!#T<C5Psatz06!sOK5!sOK7!sOK2!uFN1".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: every block boundary of deflate_fast, the four callees, and the UBSan traps (+0x78c, +0x798, +0x7a4). *)
Definition dfCu : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrU.f_deflate_fast + 0x80)); (addr! (AddrU.f_deflate_fast + 0x90)); (addr! (AddrU.f_deflate_fast + 0xa8));
       (addr! (AddrU.f_deflate_fast + 0x170)); (addr! (AddrU.f_deflate_fast + 0x184)); (addr! (AddrU.f_deflate_fast + 0x18c));
       (addr! (AddrU.f_deflate_fast + 0x2e0)); (addr! (AddrU.f_deflate_fast + 0x310)); (addr! (AddrU.f_deflate_fast + 0x3c4));
       (addr! (AddrU.f_deflate_fast + 0x3d0)); (addr! (AddrU.f_deflate_fast + 0x45c)); (addr! (AddrU.f_deflate_fast + 0x464));
       (addr! (AddrU.f_deflate_fast + 0x558)); (addr! (AddrU.f_deflate_fast + 0x5c4)); (addr! (AddrU.f_deflate_fast + 0x5d4));
       (addr! (AddrU.f_deflate_fast + 0x5f0)); (addr! (AddrU.f_deflate_fast + 0x5f8)); (addr! (AddrU.f_deflate_fast + 0x6b8));
       (addr! (AddrU.f_deflate_fast + 0x6c8)); (addr! (AddrU.f_deflate_fast + 0x720)); (addr! (AddrU.f_deflate_fast + 0x730));
       (addr! (AddrU.f_deflate_fast + 0x748)); (addr! (AddrU.f_deflate_fast + 0x74c));
       AddrU.f_fill_window; AddrU.f_longest_match; AddrU.f__tr_flush_block; AddrU.f_flush_pending;
       (addr! (AddrU.f_deflate_fast + 0x788)); (addr! (AddrU.f_deflate_fast + 0x794)); (addr! (AddrU.f_deflate_fast + 0x7a0))] [].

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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DFAST_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6u DFAST_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant (set by the prologue): s0 = S, sp, s1 = flush, s2 = 0xffffffff, s3 = -1, s4 = S + 5888 (sym_buf),
   s5 = S + 212 (dyn_ltree), s6 = 261, s7 = ~s5, s8 = 3, s9 = 32, s10 = S + 2504 (dyn_dtree), s11 = ~s10 *)
(* ------------------------------------------------------------------ *)

Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw flush /\ getr R 18 = zw 4294967295
  /\ getr R 19 = zw 18446744073709551615 /\ getr R 20 = zw (S + 5888) /\ getr R 21 = zw (S + 212)
  /\ getr R 22 = zw 261 /\ getr R 23 = zw (Z.lxor (S + 212) (-1)) /\ getr R 24 = zw 3 /\ getr R 25 = zw 32
  /\ getr R 26 = zw (S + 2504) /\ getr R 27 = zw (Z.lxor (S + 2504) (-1)).

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  HREGS R'.
Proof.
  intros R R' L (A8 & A2 & A9 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X18 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295); (19, ELit 18446744073709551615);
   (20, EAdd (EVar 32%nat) (ELit 5888)); (21, EAdd (EVar 32%nat) (ELit 212)); (22, ELit 261);
   (23, EXor (EAdd (EVar 32%nat) (ELit 212)) (ELit (-1))); (24, ELit 3); (25, ELit 32);
   (26, EAdd (EVar 32%nat) (ELit 2504)); (27, EXor (EAdd (EVar 32%nat) (ELit 2504)) (ELit (-1)))].

(* only S, sp, flush and the constants pinned: the tally blocks pin s4 / s5 / s7 / s10 / s11 to their own variables *)
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295); (19, ELit 18446744073709551615);
   (22, ELit 261); (24, ELit 3); (25, ELit 32)].

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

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

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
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
    symex_open s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_open_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT_open fuel dirs rds pinsx vbx pvx X := run_open_gen HPINST fuel dirs rds pinsx vbx pvx X.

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
  unfold DFAST_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DFAST_FRAME6u, DFAST_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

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

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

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

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DFAST_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* ------------------------------------------------------------------ *)
(* +0x80: the loop head, lookahead < MIN_LOOKAHEAD ? (fill_window, ret +0x90) : +0xa8 *)
(* ------------------------------------------------------------------ *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <? 262 then ((waddr! AddrU.f_fill_window) : word) else ((waddr! (AddrU.f_deflate_fast + 0xa8)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x80)) : word) m s6u_rom) (mkst R (head_pc X) m s6u_rom)
    /\ HREGS R
    /\ (ds_lookahead X < 262 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_deflate_fast + 0x90)) : word))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi].
  - run_open 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x90: back from fill_window: need_more (+0x60c), break (+0x614), no insert (+0x184) or INSERT_STRING (+0xa8) *)
(* ------------------------------------------------------------------ *)

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (AddrU.f_deflate_fast + 0x5f0)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrU.f_deflate_fast + 0x5f8)) : word)
  else if ds_lookahead X <? 3 then ((waddr! (AddrU.f_deflate_fast + 0x184)) : word) else ((waddr! (AddrU.f_deflate_fast + 0xa8)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x90)) : word) m s6u_rom) (mkst R (fillr_pc X) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflFast6u_1 ()) [] "#3_'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg008@S1Ef2f1f0O<g009ZS1Ff4O1g00;8S1Gg00;SS1Hg00;oS1Ig00<MS1Jf2O1O2Q1HQ!s2%g00>0S1Kg00>MS1L!uf/Mg00>kS1N!tQ$O1O2S1OO2O2f2Q!u#HQ1DQ1Ef5f4f3O<Q!td$@KS1Pg00ARS1QQ!t?&!s%+1!wE71!s/11!to+RO1S1SO1S1TO1!s$,S1UO1S1V!s:/O1S1W!t=71Q!sO5X!tf:1Q1U!sR1O1S1Yg00Bd!uy=O6S1Z!vF1Q!w7$D3S1[!vz&!t@$!yw$\O2S1]f5f4O;!vQ%EXS1^!w5M6f5g00FgS1_!y$&HGS1`!s2&IeS1a!s2&KCS1bf4O1O?!t8%LaS1cg00M;S1dQ1Nf4O1Q!xn,3Q1GQ1cQ1dg00MYS1e!sG%e!sG-cQ1dQ1[!s?%!uT'O3O2O2O2g00O<S1fQ1>!s%$Gg00OVS1gQ1Qg00P_S1hp,2fxf9g00QfS1iQ1<!wT-1!wQ-!x75!}H$j!w\%k!s,%l!wv5mg00RIS1nO3S1of7g00ReS1pO5Q!tL'0g00T6S1qf6O1f7Q1pO5!ut&Ff0O1!u~'=g00UWS1rf0Q1iQ15!ty'4O1S1!xE$!t4$tO2S1ug00V^S1vQ1Jf6!t\$3Q16Q15O1S1wQ!w@$WhS1xg00XHS1y!tV$YUS1zQ1wQ1tQ!s/&!t8+1!t8&{!t8&g00Z5S1|Q1wO1S1}O3O3S1~!w?$ZUS20O3S21!u1%Q1rf2f1O2S22Q1rf;f1O2O3!#4O$i201rpB1120!x$%i211RpB0121O2f0Q1PQ1QQ1WQ1XQ1YQ!{G5]f7f6!{$$Q!z{O9f8Q1_f7O1Q1`!s,%a!s,%bf7!zg&!y{'N!s?%!z]6Q1e!sB%!zX77!zX7!tvS:f9Q1_f8!tv%!s,$a!s,%bf8!tv48!tv>8!tv;8!tv5Q!|I-Q!|D$!zq+=Q1of;Q!{,1Q1qf:O1!s>&!{$8Q1uQ!zQ%:!zQ'wQ!y:+!y1%?!y1/!y+/!y#/!v[N<f;Q1_f:!v[%!s,$a!s,%b!tT$!v[1;!v[>;!v[;;!v[7!s{-<!s{><!s{;<!s{3!wV>AQ1of?!wV6>O1!s>&!wVB>!wV<C!wVG!u`'>!u`>?!u`;?!u`5!s]-@!s];@!s]1!v=>EQ1ofC!v=6BO1!s>&!v=BB!v=<G!v=MefB!uB;C!uB1g00[5!#5JCEfDf=!#@y&\@S23!sY/fE!sR'fDO8!sK%]QS24Q1Q!sB%fDO4!s>%^aS25fD!uq$g00`>S26!sM'p!sM,aMS27!tY+fE!vS$g00bZS28!sz%g00cdS29!vn%28fEg00e2S2:p,1pO1Q1]O3!#:j$fES2;!uy$A!sw&0O1g00f^S2<Q1@O1S2=O3O1S2>Q!sP'!w6$1Q!s?%!#95&21x!w@$!w>$!s$,!tP$!v21F!v2+E!v2$Q!v,%!s=$fE!u^$Q25fE!xs%!u{%F!sV&!sC%!uv-F!u[+!sf$Q!ul-FQ!ug3Q!u;/H!u;4!u65!{6>JQ1ofH!{66GO1!s>&!{6BG!{6<L!{6F!vs2H!vs+G!vs/I!vs$H!vs+H!vs/I!sV$H!vs5I!vb+I!vs3I!vsAK!vsH!tl'J!tl$I!tl+I!tl/J!tl$I!tl5J!t[+J!tl3J!tlAL!tlD!x_>NQ1ofL!x_6KO1!s>&!x_BK!x_<P!x_G!vQ$L!vQ$K!vQ+L!vQ/M!vQ$L!vQ5M!v@+M!vQ3M!vQAO!vQF!tW$M!tW/N!tW$M!tW5N!tF+N!tW3N!tWAP!tWB!x$>RQ1ofP!x$6OO1!s>&!x$BO!x$<T!x$G5fO!v</Q!v<$P!v<5Q!v'+Q!v<3Q!v<AS!v<D!tK'R!tK$Q!tK5R!t:+R!tK3R!tKAT!tK@!w_>VQ1ofT!w_6SO1!s>&!w_BS!w_<X!w_G!v0$T!v0$S!v05U!uw+U!v03U!v0AW!v0B!t61V!s}+V!t63V!t6AX!t6>!w>>ZQ1ofX!w>6WO1!s>&!w>BW!w><\!w>G!us-X!ub+Y!us3Y!usA[!us@!sh$Z!sy3Z!syA\!sy<!vl>^Q1of\!vl6[O1!s>&!vlB[!vl<`!vlG8f\!u^3]!u^A_!u^>!sf$^!sfA`!sf:!vD>bQ1of`!vD6_O1!s>&!vDB_!vD<d!vDI`!uKAc!uK:fV!#RJOcfbQ1_faO1Q1`!s,%a!s,%bfa!#_`+g@S2?Q1Qfcg00hIS2@!ti'LQ13O1g00iWS2Ag00j6S2B!s8$jUS2CQ1dQ1_fbO1O2g00kmS2D!s:/O7!x3$!t'+mES2E!t''MQ2A!s%$BO1O1S2FQ!sw&`!sc%Q!sr&`!sr9nQS2G!sr-!se+a!se1a!se-g00o]S2H!sj&10nS2I!sj%!v`&1SQ1b!sX$6!sV$12:S2J!sV$!sH$!sD'!#Lq$13IS2K!sA23!sA%4cS2L!wrMdfc!sg'<g0166S2M!sK$!vk&!u~&!uF&!sQ'5O!#<F'!~w@gQ1ofe!{Y6dO1!s>&!{YBd!{Y<i!{YG!w}$eQ!yq3!xn'!x&'_!t6$!x&+!s5&!xi/fQ!yX0!yK-e!yK1e!s`6!yF:!s`0a!s`0H!s`&!y<7e!y<&Q!y7%f!xt+e!y7&Q2K!s<2!#5k$!y,Ngff!sb'<Q!y$-e!y$%!s,$!u$$!sL'!y$2!us'g!vU<f!vU1f!vU3g!vU<!s`0a!s`0H!s`&!vU7f!vU1g!v?+f!vU-!s<1!vUThfg!sb'!vU0f!vU%!s,$!u$$!sL'5!|UHkQ1ofi!|U6hO1!s>&!|UBh!|U<m!|ULi!x:<h!x:1h!x:3j!x:<i!x:1i!x:3j!x:9i!x:1j!w|+i!x:-!s<1!x:Tkfj!sb'!x:0i!x:%!s,$!u$$!sL'5!{g7k!uq<j!uq1j!uq3k!uq9j!uq1k!u[+j!uq-!s<1!uqTlfk!sb'!uq0j!uq%!s,$!u$$!sL'5!{'FoQ1ofm!{'6lO1!s>&!{'Bl!{'<q!{'Lm!wV<l!wV1l!wV3n!wV9m!wV1n!w@+m!wV-!s<1!wVTofn!sb'!wV0m!wV%!s,$a!s,%!sL%5!zG0!u5$o!u59n!u51o!tw+n!u5-!s<1!u5Tpfo!sb'!u50n!u5%!s,$a!s,%!sL%5!ycDsQ1ofq!yc6pO1!s>&!ycBp!yc<u!ycG!vr$q!vr9p!vr1r!v\+q!vr-!s<1!vrTsfr!sb'!vr0q!vr%!s,$a!s,%!sL%5!y#-!te$s!tO+r!te-!s<1!teTtfs!sb'!te0r!te%!s,$a!s,%!sL%5!xWBwQ1ofu!xW6tO1!s>&!xWBt!xW<y!xWG!vJ$u!v4+t!vJ-v!s<+u!vJWwfv!sb'!vJ0u!vJ%!s,$a!s,%!sL%5!x/+Kfw!tJ+v!tJW!vw$!sb%!tJ0v!tJ%!s,$a!s,%!sL%5!wl@{Q1ofy!wl6xO1!s>&!wlBx!wl<}!wlGKfy!v/+x!v/W{fzQ1bfy!v/3y!v/%!s,$a!s,%!sL%5!wQ&!t2N|f{Q1bfz!t23z!t2%!s,$a!s,%!sL%5!w9=p+01@Q1of}!w<6|O1!s>&!w<B|!w<;p+01B!w?G!uuN~f}Q1b!tB$!#x|$17FS2Nf~!ti$!sn%!s3&Q27g018[S2O!sz@Q1bf}O1O8!v,$f~!xf&8f~g019kS2P!sS'O2S2QQ1DO!#XC2p+01A!#c3@!wq-!tm$`!s,%a!s,%bf~!wqEDQ1o!vr$!wt5!tO$O1!sD,!wzA!sU&!w}=F!w}C!s@%f0Q2N!ss&!wE+!tS$!wH'Q!wCE!t['!wF$C!sd%!wI&!uF%!w:=D!#gGB!t`,C!t`RB!t`'D!sd%!t`-C!t`>E!#d|>!xr,!t`+`!s0+a!s0+b!s0&!x~CH!x~&F!x~9E!x~%F!x~JE!x~?J!x~K!w7,E!w7RE!w7'G!u+$!w7/F!w7>H!#i5B!tNKF!tN'H!tS$!tN/G!tN>I!#g&<!x]1G!x]+G!x]+G!x]+G!x]EL!x]&J!x]9I!x]%J!x]JI!x]?N!~]M!v}KH!v}'!tL&!v}-J!v}>L!#k%Ap+01K!sf>M!#k%:!wc1K!wc+K!wc+K!wc+K!wcEP!wc&N!wc9M!wc%N!wcJM!wc?R!wcM!v=$M!v=>P!v=IN!v=+N!v=+N!v=+NO1O5g01:Hg01:cS2R!t%$O1g01<BS2S!s5&f>O3Q!sC/=]!s5&QO1Q!sM%QO1f?O3!s4-!tZ3Q!tZ+Q!tZ+Q!tZ+Q!wq%!vs%d!#eq'p+01RO1O2Q1O!wE&!sF/`!sF-!$=I6!#U6&!sM-e!sM2g01>8S2Tg01?LS2U!t^&RO!w#$!s5$!sW&1S2V!t'-g01@kS2Wg01AHS2Xg01AhS2Y!sA%BHS2Z!sr/O2O1S2[g01CiS2\!sA/S2]O2Q2WQ2XQ!sf$Q!sa%!tF'O2S2^O1S2_Q!s_%!s?/`!ta&HQ1IQ!so$1HQ2_Q2[!ys%!#<A&!{k?W!{k&U!{k9T!{k%U!{kJT!{k?Y!#E-E!xq5T!xqBU!xqIU!xq9Q2TQ!xg+U!xg%!xX/!wa6!sO'!xD%aQ!x?+!s<$S2bO2Q!wa2b!wa,a!wa1!uH7V!uHIV!uHFV!uHKV!uH,c!uH,!s<$S2d!uH5d!uH,c!z%K[!z%&Y!z%9X!z%%Y!z%JX!z%?]!z%S`!sy'!w?FY!w?FY!w?KY!w?,e!w?,!s<$S2f!w?5f!w?,e!y_>!tw$Z!twFZ!twKZ!tw,g!tw,!s<$S2h!tw5h!tw,g!y6I_!y6&]!y69\!y6%]!y6J\!y6?a!y6Sa!sy'!vnC]!vnK]!vn,i!vn,!s<$S2j!vn5j!vn,i!xe2!tN/^!tNK^!tN,k!tN,!s<$S2l!tN5l!tN,k!x<Gc!x<&a!x<9`!x<%a!x<J`!x<?e!x<I!vE/`!vEKa!vE,m!vE,!s<$S2n!vE5n!vE,m!}R4!t/7b!t/,o!t/,!s<$S2p!t/5p!t/,o!wLEg!wL&e!wL9d!wL%e!wLJd!wL?i!|bM!u~7d!u~'!u{,!s9&!ux3!sE'e!sE&!v+&!sx4!sF&!s&$2!sf6f!sfBf!sf,!w'Ak!w'&i!w'9h!w'%i!w'Jh!w'?!#}LF!u]2h!u]Bi!u],g01ELS2q!#5O,_p+01!#zQ$1d!#vJ$p+01l!$0%;f0!$/t'!v:$!t&$7i231z!tr$3ftQ1OfEO6!st,k!$0w<1O!su0!#{t&!tr0`!t7+!tr0m!$$F1!th,!sW$!#x7%!tc&q!#>6+fB!tj/l!$%42!sN+!st0k!tg7a!t6+!tg0n!#z&1!tg,!sW$m!tg0n!#9g+f?!tg/!#zp3!sN+!st0!u]&g01Eh!#f2B5flushp,2ra!#Ud,p,2HHO<!zl$!|S%D!sD$!yj$!s0$g01GAS2rQ1M!$pz&!s%/!$yy$2!#K~$1S2tO1S2uO2S2vO2S2wO2S2x!t,-Ip,1SO2S2y!zs$W!#v^$!$y]:!s+%{O1S2zO1S2{!t5%!s$,S2|O2S2}Q!t=%~O2S30!t=%g01G^S31!|?$!zA&O2S3!|<%W!zU-OO2S33!si$O2S34!t}/!y8+O2S35!sa'E!sa06!tL%37O2S38!sd1G!sd,9!sd'!xI+K!vs$!#?Z'!tL$:!ss&;O2S3<!ss1:!ss,=!ss'!$CB,2S3>!sd&?O2S3@!sd1I!sd,A!sd'I!}Q-!wH-!x>'O1S3BO1S3CO2S3D!t'&EO2S3F!t'/g01H:S3G!z/$O!#4@&WQ!s8+Q2`O2!w$+H!s_/IFS3I!s_,31!s_$!s8'!|}&2VO2S3J!sj-KO2S3LO2S3MO2S3NO2S3!wT$PO2S3QO2S3R!#8i$2xQ3R!#84?23!#84$21!#84720O1!sD,!#84C20!#84=25!#q8F!u$%GQ30Q3Q!u1A7!u1&5!u194!u1%5!u1J4!u1?9!u1F!u$&GQ34Q3P!u1A;!u1&9!u198!u1%9!u1J8!u1?=!u1G!u$%GQ38Q3O!u1A?!u1&=!u19<!u1%=!u1J<!u1?A!u1G!u$%GQ3<Q3N!u1AC!u1&A!u19@!u1%A!u1J@!u1?E!u1G!u$%GQ3@Q3M!u1AG!u1&E!u19D!u1%E!u1JD!u1?I!u1G!u$%GQ3FQ3L!u1AK!u1&I!u19H!u1%I!u1JH!u1?M!u1G!u$%GQ3HQ3K!u1AO!u1&M!u19L!u1%M!u1JL!u1?Q!u1GHQ3Kg01JQS3Sg01KgS3T!#An$!#oa$Q2|g01M8S3Ufnp+01bg01NOS3V!#GE12N!tZ$2S3WO1S3X!#;o&XQ3W!s>%YQ3VQ2^O1S3Z!sD'_O2S3[g01O4S3\Q1MQ2uO2S3]Q!#?R$1MO2S3^!sU'u!#:r$1IQ2v!#lz&S3_!s/'`!sN&!s\%ag01O\S3bg01P8S3c!t,%f1O3pB0000i242Ha!v+$4S3dQ3aQ3b!t9'!t-+!vX$4S3ef1g01P\S3fg01Q6g01Q\!t<'O2Q3^eS3gO1S3hQ3_p-0Q1dQ1|g01R=S3iO1g01RiS3jQ!s3&SIS3kQ1df!v<$lg01SgS3mQ1d!sE$TES3ng01TiS3o!s;'UTS3pg01V3S3qQ3qg01VSS3rg01W3S3sQ!sQ&Q3pQ!sG$Q!sB%WS3t!sB:X;S3u!#kW$XfS3v!u,$IO2S3wg01YIS3xg01Z0S3y!sA$3O2S3zO4g01ZSS3{O7S3|g01[3S3}!t27f3O6S3~O7S40Q2<Q3qO1Q3|O8g01[W!sX,rO2S41g01\9f0f2Q3fQ1xg01\kS42O2S4!%&#$xg01]Kf0f2O2Q42O3dg01^7!u,%f1O3O4S44i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!x{$8i294__p!s4%9S45!x<'!#BG%f0O!%:D$46!s7&!s3$7!yG-8!s+$9S48f0Q2~p,1SfOO3i2:7__arith!tG$:i2;6__sat3!s6$;i2<!s6%2!s6$<!s<'=5cstr0!s5$=i2>4cstr!s4$>Q3XQ3YQ3ZQ3[Q3]Q3`Q3dQ3eQ!|_%1LQ1;O1S49O2S4:Q!|\+49!|\,rQ1M!s7$S4;!|g+4<!s/'=!|&&!|R%49!|R,!|L&4>!|L0!sk,!|L&4?Q3hQ4<f4Q!|2$4@!|2/!{x$Q!|$&Q3lQ!{l&Q3n!yg7Q!{N9Q3~Q!{L9Q!{G'^VS4AQ1dQ3zQ!{P%2|O2O3S4BQ!{M$_9S4C!sG$!{n%MO2S4DQ10Q2tO1O3S4EO4Q3{O7O7S4F!{5,!tF>Q!t'$Q!s~%4DQ1<O3S4G!sn'8Q41Q44!zg%!z[%!zR%!zJ%!zB%!z?+f1!#J+$f0!u1$!#I8&4H!s=&1!s=%!wG2!zL&f0Q2y!zI$RO3!z>'?!z-%!tI%?!z-%!z:1@!sH%!tq%@!sN-=!z?%O:!#P0$_\S4I!tV$}g01`6S4JQ3!#tE$!s>$g01aAS4K!s;$!#Qq$!sT$|!#3v$4LO2!sQ'!si%bLS4M!si0Q2WQ!s9&!#RG3RO1S4NO1S4!$|:$1S4PO2S4Q!t9&!t-%O2Q3SQ!#;''P!#O[-Q3Ufop+01_Q!#:~4!s{%2S4RO1!#:{+4!#{y$!}36hQ3_Q45Q!~`$3?!t6+f@!wB'!w25!vt/g01cZ!#Vn%3HWF!#`%+!#[@%!%8W+!}}%!%Nu'!#V^+9O1S4SO2S4T!up%!uL4P!uL'U!uL0U!uL:4:Q4=Q4>Q4?!#3e%4SO2!#3Z,S!#3Z'4T!#3O+V!s/%!#3L0S!#3L2!#3I0T!#3I0Q3hQ4VQ4@Q4<f7Q3gO1!#3I,!#3L3g01doS4W!~&$kQ1df2O2f1g01eMS4X!}a$O4!#3oZ!#;-84O6!~gB!#4&%g01ekS4!wP$!#<D%!%X0%2S4Z!#4&&\O2S4[O3O3S4\Q3xQ!#4&,!#4#I!s]%!#3qJi2A4__x!#DN$A!#4#0dQ1Gf2!#4&'1Kf1!tp$!#41'!#4-'1Kf2!sA'!#457A!#4;'3=!zt/!|-'GO!tp%:i2B!#4$$7!s6$B!#4$,!|D5!#4F%i2C!sZ%!uP%C!s`-!|f&i2D1H!s1$DO:Q1G!#3_%3>Q!#4]1Q!#4X%!#[q,!zZ$]!#4]%]!#4],3>Q!#4X24Q!s_/!sT%O2g01fNS4^!tG,2}!#4x&!#aA-!#`J-!%VP17O1S4_O1S4`!#\G&!s$5S4a!tX+!#aH;!#aQ0!su%S4b!sx;c!#6G/!u5-W!#7E-1WQ!#6v$d!#6v1S4ef!#jZ$gaS4fQ4eO1Q!v$/3>Q!u+-4c!v^5!sO,!tB-4d!w/7S4gf!s6$fQ4g!~n$i6!#fUdHQ1I!sN'O2S4hQ1H!s6'!w-$4O1S4iO2S4jO2p+02H!$}pNp+02Up+02T!#l5$2SO!$7w%!s0%a!s0+b!s0&!%QN$!#ib&2U!$w0D!t,$!vI$!#mF,!s8%!$mi,!ss&!$nN8!si4`!si>!$g48!si4a!si3H!si,!$a:5!sT'!$a=+!sR$!sI$!sE-!$\8%!sB83!sB$L!wcPV!t`%!sk,<!$<p02T!ww+T!ww+T!ww+TO!$}qKp+02Y!#V'%W!#V'8V!#V'$W!#V'I!$4%$!#V'9[!#dxF!xD'W!y|IV!y|4V!y96X!y|?W!y|4W!si9!y|=W!y|4W!y|6X!y|<W!y|4X!y`/W!y|1!sB4!y|WY!t`%!sk,!y|3W!y|+W!y|+W!y|+WO!$~m:!t'$!w6?X!w64X!w66Y!w6?X!w64X!w66Y!w6<X!w64Y!vr/X!w61!sB4!w6WZ!t`%!sk,!w63X!w6+X!w6+X!w6+XO!%#NIp+02]!~2&[!~29Z!~2%[!~2JZ!~2?_!~2O[!y,?Z!y,4Z!y,6\!y,?[!y,4[!y,6\!y,<[!y,4\!xi/[!y,1!sB4!y,W]!t`%!sk,!y,3[!y,+[!y,+[!y,+[O!%$A8!t%$!vI?\!vI4\!vI6]!vI<\!vI4]!v,/\!vI1!sB4!vIW^!t`%!sk,!vI3\!vI+\!vI+\!vI+\O!%$qGp+02a!|N&_!|N9^!|N%_!|NJ^!|N?c!|NO_!x@?^!x@4^!x@6`!x@<_!x@4`!w|/_!x@1!sB4!x@W!tt$`!sk-!x@3_!x@+_!x@+_!x@+_O!%%[6!t#$!u\<`!u\4a!u@/`!u\1!sB4!u\W!sc$a!sk-!u\3`!u\+`!u\+`!u\+`O!%&&Ep+02e!zt&c!zt9b!zt%c!ztJb!zt?g!ztG!wS'c!wS<b!wS4d!w7/c!wS1!sB4!wSWe!sp$!sk-!wS3c!wS+c!wS+c!wS+cO!%&c4!s}%!tj-d!u-1!sB4!u-Wf!sp$!sk-!u-3d!u-+d!u-+d!u-+dO!%'+Cp+02i!yY&g!yY9f!yY%g!yYJf!yY?k!yYG!v}'g!va/f!v}1h!sB/g!v}Zi!sp$!sk-!v}3g!v}+g!v}+g!v}+gO!%'_/!sx%!te-h!teZj!sp$!sk-!te3h!te+h!te+h!te+hO!%'zAp+02m!xb&k!xb9j!xb%k!xbJj!xb?o!xbG!v\$k!v\/j!v\Zmp+02l!sk&k!v\6k!v\+k!v\+k!v\+kO!%+OVp+02n!vv&!sm$l!tG6l!tG+l!tG+l!tG+l!$oUC31!w{&o!w{9n!w{%o!w{Jn!w{>33!w{G!v>P30!tk&b!tK'<!w'$N!sB$!ts$!su&!s6+!$u>K2o!$u>%31!sd%!yO%!s8$0!$q?<32!%+lJ!tb+`!s0+a!s0+b!s0&!x,C5!x,%33!x,832!x,$!sD&!x,D32!x,?7!x,C!s@%f!%+x%32!wF23!wFQ!t[$!w4$4!sd%!wF-3!wF>5!%+xK34!t`R3!t`'5!sd%!t`-4!t`>6!%+xK!t`%`!s0+a!s0+b!s0&!x~C9!x~&7!x~96!x~%7!x~J6!x~?;!x~K!w7,6!w7R6!w7'!s'$7!w7/7!w7>9!%+xi37!tN'9!tS$!tN/8!tN>:!%+xI38!x]+8!x]+8!x]+8!x]E=!x]&;!x]9:!x]%;!x]J:!x]??!~]M!v}K9!v}';!tL%!v}-;!v}>=!%+xD3<!sf>>!%%aG3<!wc+<!wc+<!wc+<!wcEA!wc&?!wc9>!wc%?!wcJ>!wc?C!wcM!v=$>!v=>A!v=I?!v=+?!v=+?!v=+?O!%+x$jLS4k!#=iB!#tx=Q2Fg01kaS4lg01lLS4mQ2F!%q&&!s%/FO1S4nO1S4oO1S4pO1S4qO1S4rO1S4s!$'p%!$,@$8O1S4tO2S4ug01ldS4vg01mIS4wQ1dQ4mQ2XQ31g01mhS4xQ2FQ1MQ3fQ1!$5|&yQ4sQ4t!s:&!sr%zO<!$-243!$LU$2S4{O!$-2-{O1!$0X=!$8t2!$+2%!$+0+!$&#?Dg01nJS4|!$&{%!tm%}!$&7%!$&5:Q4uf!$<a$!$1bAO4O>Q28!x>%g01o1S4~!v9$dg01oNS50g01ojS51!s<%O2S52!x8$20JQ1D!xr%2sp!xw1O6S53g021\S54!s`%Q1IQ1IO4S55O4S56O3g022<S5!$A8$dQ56O3!{+%1GQ1H!#rI'g022YS58Q1<f0O2S5!$>=%59Q33O2O2S5:f4f1!&`P%2S5;O2i2E2Hx!|A$E!s+$2Q1=Q5:!|,0!%E@1!sQ$!|,$!{Na4nQ4lQ4m!s/$!zl'L!$dW,5<!x6%5=Q4vQ!zg1Q4xQ4nQ5<!zN&5<O2!z_&!zT:!&I2$2S5>!zT/5>!zT}!zI%5<O2S5?Q4|Q!zOE5=!zOVQ!zJ'Q50Q52!v6$3Q!yV%@O3Q!yQ,@!yQ2!#mh&!yB/6!yB%Af6f1Q5;!#6O%!y4/A!y40F!y4zo!y4'o!y4,\!y#&B!y#:oQ1\!#4c&\O2S5C!y&AD!y&'D!y&0D!#4X}[!xwJB!xwgo!xw,E!xw0E!xw2G!xw6:!xw%Ff8!xw;F!xw0H!xwzq!xw'q!#3,/RO1S5G!y#&H!y#:qQ5G!#3$&G!#3$BF!x|'I!x|0I!#3$~!th'S5J!y/JH!y/gq!y/,K!y/0K!y/2I!y/6D!y/%Lf:!y/;L!y/0J!y/:g023CQ1D!y-/!#;i3p,2HLO8!st$dg024YS5!&J`$!xh%NQ1IO3g0259!sqK31!$vY'g026O!s^P!$ry,g027h!u6PQ5M!vq,!u6%O!u6'9A!tVR:!tV-:X!scQ!$t+,g02;m!u<U!#vK+O2S5P!u<'=D!sqUE!sq0Q!sq'>[!sqK4I!uM'!$ur,!t-%3J!su$!u]$@0!tjLHQ1!uZ,!sc$AF!scRE!sc-B\!weL2p+03RQ1Fp+03W!#M1/rp+03X!&qA%4t!&rF$5RO2Q1v!{5$!#fi%!sU71M!sU&S!sU$Q!%fW&3CO2S5TO1S5U!sd>LQ4_O1S5V!sl&W!tC&!$A`%!tG?LQ12!sd&XO1S5Y!si&Z!tW%!%%]5!s%a2!%t^$!s$RS5[O1S5\O1S5]!v#A`O1S5^!u<&_!u<z!s%55[!u<E!s$CS5!u3$a!wuC1!%TZ$5b!u\&c!yK&!%,X8!%%?'{!s\%d!tA1eO2O1S5f!tCA1!tC$S5gO1S5h!tF&i!tF:1Q!'&\+S5jO2S5kO1S5l!uOD{O1S5mO1S5n!t2&o!x002Q!&}c$O1S5pO1S5q!sy@2zO1S5r!sq&s!sq$g02D1S5tQ5kg02DOS5u!$US%O1S5v!ysAOO1S5w!sv&x!ti%5<O1S5y!v^C4N!u,%z!sd&{!uO,:O1S5|O1S5}!slA!~g$~!sg%60!xd=!vH$!$PX0S61O2S62O1S63O3!xW?S!sV%4!t6&5!u]&tQ62Q!vK/66!&{q&!s$3!#\u@Z!#\u%X!#\u8W!#\u$X!#\uI!&Vg;p+03!&VjF!v$/ZQ!#7WA[Q5SO2Q!#746[Q!#6vE[Q5ZO2Q!#4s6[Q5_O2Q!~]7[Q!~B$!}[7[Q!}=$!|j7[Q!|L$!|27[Q!{t$!{U7[Q!{?$!{77[Q!zt$!zd7[Q!zN$!yq4[Q!yV$!yA?!so1\!w#=\!w#G\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#:\!w#A!}@A^!}@&\!}@9[!}@%\!}@J[!}@?`!}@R^!xv=_!xvG_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv:_!xvC!sm1`!vbG`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb:`!vb?!|XAb!|X&`!|X9_!|X%`!|XJ_!|X?d!|XRb!xYGc!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY:c!xYA!sk1d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;:d!v;=!{lAf!{l&d!{l9c!{l%d!{lJc!{l?h!{lRf!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2:g!x2?!si1h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv:h!uv;!{$Aj!{$&h!{$9g!{$%h!{$Jg!{$?l!{$Rj!wm=k!wm=k!wm=k!wm=k!wm=k!wm=k!wm=k!wm:k!wm=!sg1l!uY=l!uY=l!uY=l!uY=l!uY=l!uY=l!uY:l!uY9!zFAn!zF&l!zF9k!zF%l!zFJk!zF>40!zFRn!wP=o!wP=o!wP=o!wP=o!wP=o!wP=o!wP:o!wP;!se040!u<<40!u<<40!u<<40!u<<40!u<<40!u<940!u<7!yd@42!yd%40!yd9o!yd$!sD&!ydEo!yd?4!ydQ42!w3=3!w3=3!w3=3!w3=3!w3=3!w3:3!w39!sc14!tw=4!tw=4!tw=4!tw=4!tw:4!tw5!y&A6!y&&4!y&843!y&%4!y&I43!y&?8!y&R6!vn=7!vn=7!vn=7!vn=7!vn:7!vn7!sa18!tZ=8!tZ=8!tZ=8!tZ:8!tZ3!xHA:!xH&8!xH97!xH%8!xHJ7!xH?<!xHR:!vQ=;!vQ=;!vQ=;!vQ:;!vQ5!s_1<!t==<!t==<!t=:<!t=1!wfA>!wf&<!wf9;!wf%<!wfJ;!wf?@!wfR>!v4=?!v4=?!v4:?!v43!s]1@!sx=@!sx:@!sx/!w+AB!w+&@!w+9?!w+%@!w+J?!w+?D!w+RB!uo=C!uo:C!uo1!s[1D!s[:D!s[,!vJAF!vJ&D!vJ9C!vJ%D!vJJC!vJ?H!vJRF!uR:G!uR,g02Dm!$',%!%Sq3!#uj'!|6$S67O1S6!'pK02S69!sU$!&-p'!#|176!%vT$!#vN':O1S6;O2O2g02FB!tc$p!$;D&+04Fp+03nO5g02GX!$qd$4G!#{s65m!s{,<O2S6=Q4o!vj&F!$Q,$2H`S6>!%F%+I!tC$IBS6?!v4$d!sA/3S6@g02IeS6A!sY0S6BO2Q6BQ1xQ6?Q6@!y+A!%oS%4!%oS4xQ1=g02JBS6Cg02J`S6D!u#&L!v]&kO1S6EO2S6Ff!~Z$!'|e:!s5;9!w4/!v;%G!s51H!#z?%I!t_%Q6A!tR/!uf$J!tF7!s+$!ss3K!ss&L!ss'!uG/5<!u862!sy1!s/%k!u&1!t+'!$1U%6N!t^:!s2+!+#C46O!sb&Pn010!s#$20000!s401!s41!w|,!}dE!%t3>4!%t3D1Q!z'$K=S6Q!sx&KO1Q6E!z`$K_S6RQ31!s@2Q1HQ6E!s;,O2!w6,!sJ'S6SO3Q6F!zk$!sj-M!sj7M!$8b$!{4?S!{4&Q!v6$S6T!{73Q6Cf2Q42O2Q!yi5P!yi+UQ!y:5P!y:&S6VQ6NQ!wqAS6W!wt5Q!wtJP!wt?U!wt9S6X!ww0!vi+N!wo,LCS6Yg02LdS6Zg02N2S6[!#4c%Pg02O>S6\p+04Rg02PHS6]Q1dQ1zQ1d!#4~$zQ1dQ5T!s9'!#3|&!s=$!t<%OO1Q1|Q1dO1O3!s$%g02PeS6^!s0$R2S6_!$_r$!sR%a!s0&g02SDS6`!s5,TjS6!sD'O4g02VPS6bO4S6cO3S6dg02WZg02XhS6e!$_B6!s%X4sO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6!sl$tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~Q6<Q4oQ!uG/!s@$70O1S71O1S72O1S73O4S74Q1zQ!x8$Z6S75Q20g02[DS76Q6eQ!sT%7g02\6S78Q1IO1O4S79!s\%Q75Q42g02]DS7:Q73Q78Q6EO1S7;O4S7<Q1|Q6ZO1O3S7=O3S7>g02^6S7!%<=%4PQ!#:c-!x<$!s0'f8g02_FS7@!y12d!#:h$!{O,f0O3!zu$3!$O44!%m;%2S7AO1S7B!$O7+7A!s>%C!$O:$g02_dS7D!$E^17EQ35Q3a!s^&5QO!%cp+000S7FQ7D!$IC17GQ!&>+$1I!s7&H!se'O!se3IQ7Dp!$L5'7JQ2yQ!sU,N!sU3K!$Q1/7D!$HO17LQ39!t|-P!sf3Mf2!%w@$7NQ3_!vd$!%w==!$Qj?zg02`US7OQ3z!$QdA!wc$8S7P!x'+f0!w{%1!s>$Qf0!x<&YO1O1!$R6$i2F7!%{y$!$RG$Fi2G!s7%28!s7$Gi2H!s7&9!s7$H!sN'I!s_&!sp%Ii2J!s7&!%|\$Ji2K!s7&!%qY$K!$S8-Q5M!z+-!%ps%KQ4tQ2XQ4oO1S7RO2S7SO2S7TO2g02a<S7U!s[-7TQ4l!#E2&I!s?,O2S7V!#6U+!sQ%O2S7W!#Ea$!sC3!tK/1\O2S7XO2S7YO2S7Z!tH%_S7[Q7VQ7W!s+$Zg02bHS7\!s4$VQ3fp-0Q7VO2O3Q4!%n/$d!t3$df!%qE$!$Y?$!$i9$2bnQ31!$g>$O1i2L1y!sJ$L!sP%S7]!}_7!$_P&!u\,Q7TQ7Yg02cLS7^!tC&!s%/2r!tO/!s19!sJ$!t|$f!tk%d2S7_!ty+dUS7`Q2r!t|&4O2i2M1m!sc$Mi2N1n!s1$N!v`$MQ4yQ7SQ7XQ!t^81K!t^E!sJ$!t^+Q!tY'Q7`Q1K!tT,!tO%!tJ&4t!$\V$Q7RQ1\g02e9!$]5%!u~&XQ2X!t>:4w!t8&2Xf0O1!t$&2!$cd%5CO<OBOBS7aO<O6Q7BQ!#4x&Q7EQ7FQ7GQ7IQ7JQ!#3;1!%wv$!y`%b!%wy+7X!%wy'7Y!#3=&S7c!s/'d!%w|/7X!&+J37e!%x#/!sk,!~D$4S7fQ7LQ7MQ7NQ7cf5!#46%g!&+P_!#4P@Q!$rg'6EO2S7h!#4V%S7i!%vX+!t$9!&42-!%xl9|!tMG!&+=+0Q1:O1O3!&,/+7jO8S7k!&+IO31f0!uD&lQ1GQ47f2!#Q~+I!s3$31f!|M%MQ5|O2S7m!#HX$!x7%n!w\-!&+_+1H!}w&\O!&Si%7o!s8,f=!#7C$!%wX%!#6D$!#6l$!#71$!#6~-!#6s$!sJ-Ki2O!#6n%!sg%Oi2P!s7&!uf%P!#7#-O4O3O6O8Q1fQ3j!+7a$7pQ7p!#Fh&?Q7pO1S7qg02e^S7r!#?3%Q!$Km$g02fdS7sQ!#E_$SQ!#EZUP!#EZ4Q6^O3Q!#EP'P!#EP'PO1Q!#EK$!s0$!s:'O4Q6bO4S7tQ6~O2Q6<O2O1Q4oO4g02gnS7uQ7pf0O2S7v!#W[%dg02hPS7wf0O1Q7sQ7tQ73O2S7xO3O2i2Q2bs!x~$QO2eQ!#HH+Q6cQ74O4eQ6YQ6ZQ6dQ79Q7=f4!#Ac%7s!sI$7O2!s1'!#CT%2O3!so49!so1!#CM'f0Q31!sf'3!sq,;O2!t]6<O4eg02iMS7y!sq%O2O6O6O6g02inS7z!sU/!#E#%4Q7>O3O4S7{eQ7{g02k;S7|!sf$!t,'QQ7tO3S7}!s['<!s/'!#En'4!#EP-~O3S80O3S81f0O4Q!tG+QQ7tQ81O4S82eQ82g02lOS8!#\/0TQ5RO2S84!$Nl<4TQ5SO2S85Q5UO3S86!sG6WO2S87!$;e1S88!sQ6ZO2S89Q5]O3S8:!sG6_O2S8;Q5aO3S8<!sG6cO2S8=Q5fO3S8>!sG6iO2S8?Q5lO3S8@!sG6oO2S8AQ5qO3S8B!sG6sO2S8CQ5vO3S8D!sG6xO2S8EQ5yO3S8F!sG6{O2S8GQ5}O3S8H!sG560O2S8IQ63O3S8J!sG65O2S8KQ66O3S8LQ3bO2S8MO2S8NO2S8OO2S8PO2S8QO2S8!x5$!wn$TO2S8UO2S8VO2S8WO2fiQ83Q86Q8Wfe!s1$8Q8Vfa!s1$:Q8Uf]!s1$<Q8TfY!s1$>Q8SfU!s1$@Q8RfQ!s1$BQ8QfM!s1$DQ8PfI!s1$FQ8OfE!s1$HQ8NfA!s1$JQ8Mf=!s1$LQ3bf<Q1nO4!s$;!uv,!zJ$Q!#58'T!#58VQ!#58C!'8j'!s0$!#58$Q!#58'Q!#58+8XQ6~O2S8Y!|&185!tu&8XQ6eQ70O1S8ZO2!sL27!sL,77O2S8[!sG29!sG-8Q5\O1S8\!sm4;!sL1`O1S8]!sL4=!sL+g02ljS8^Q6~!sW$eO1O2S8_!sY4?!t#,!sT,j!sT%`!sT4A!tU1pO1S8a!sL4C!tU/n8S8bQ8`!sW$!$^6%1S8!}z$d!sa4E!t/1<O1S8eO2S8f!sO2G!sO1|O1S8g!su4I!uT66!#S9$8h!sT4K!sT-bQ8hQ!tt%i!sO&3bO2!s$;S8jeQ8jeg02oFS8kQ8X!z{%1zQ51Q1dg030TS8lO2S8mQ!%4w$8lQ4tQ6~O4Q1zQ!s=/1MQ8Z!s=55VQ77!s=6YQ8\!s=6^Q8]!s=6bQ8_!s=6hQ8`!s=6nQ8a!s=6rQ8d!s=6wQ8e!s=6zQ8g!s=6~Q8h!s=564Q8iO4Q1|Q8m!}w,!s$5S8nO3S8oeQ8oQ8!x8$2yQ31!$l/?!s%~!s%C6:O1S8p!#iS2!s$qS8qO1S8rO2S8sO2S8t!{H$!#T]&5TO2S8uQ31Q5TQ!sM%vO2S8w!sM&4h!v`$!#6S%5GO2S8xO2S8y!sn0!#6f$R!|Y%z!#U0+RO!%:?&6:!t]%{O2S8|O2S8}!#:b%~O2S90O2Q83Q2yQ8s!#]p5!'FJ%S91O1S92!#]p+9!s>&3!#OvG!#NS'!&KN,!&W0$p+02XO!&KL-!#IdG!#IB-Q92Q!tVU!#Ov[!&SqJ!#P%-!xO$94!&SnOS9!&[2&4HQ31f1!sl$!#Mo4S96!&SS'!vlfO4Q83Q8wQ90!s/$uQ8v!w$~!w$7!#Rk:!%4MD!#3t'!%Ay%1S97O2Q3x!#av,3~!&KzJ3wQ3xg031b!x>&!t3%3CO2O3S98!x=R9!&`I/97!&`I&!|c'Pf1!%%Z$9:!xV9;f0Q2w!%'X$+02\!|E~!|Eu!&^gX!w<$!&P}U98Q4|Q!}$T<!&]s0f0!&P`&31Q9:!}7<=!#X'$97!wb$O2S9>!wlk!}E&yQ8~Q83Q4hQ8x!x$Y!#6w'4j!%@T'+02:!y\~!y\~!y\W!%Sv%iO2!ydR!#7q$5J!ydR?!yd4!tJ$2!#7t$5G!yc9@f0Q4h!win!yY&}Q3b!s/$zQ8|!yYb!#`F-p+04Y!y[~!y[<!yXY!#em-!#=UK{!yI+S9A!xmCQ1dQ7l!#=I%{O2S9B!xV/!#t6'\O1f=O2!vW_O4!#T|,!#DG-g032ES9C!#Tl%U!#TlVR!#TlCR!#Tl'R!#Tl'R!#Tl'R!#Tl+9DQ6}O2S9E!#6J%EQ8rO!#g{&!#FK&9CQ9DQ70O2S9F!sO&F!sO>1O2S9G!sO&G!|_$!sO92O2S9H!sO&H!x=%2!#PW,S9IeQ9Ieg033OS9JQ9DQ!#P@$4wQ1dO2S9KQ54!#pe%6}Q8rO4S9LQ1zQ!s@/70!s@&M!s@4!~N$4S9N!s@42Q8{O4S9OQ1|Q9KO1S9P!#Mq'9QO2S9ReQ9RQ83Q!#>|'1I!wL,!&U4'!s0$!wL%T!wL+TO1Q2Bf0O6S9!&j0%9SQ1LQ67O1S9T!uv%U!zZ$!v[%!t2Z!'J%&O6S9V!t7&VQ1LQ8pO1S9W!t7%X!t7%S9Y!t:_F!t5%Z!t5&ZQ!t,'[!t,'\!t,^4n!t,%]!t,&]!t,+^!t,'_!#MZ$9`O2S9aO2!#VY$4^S9b!t5,f0O2Q9Ue!#vS%83Q9YQ9a!sR%6<S9c!tW,!sR%X!sR/\Q9`Q1dQ9c!tt,!sM%[!sM/_Q3b!sM'!st1^!sM'!#3&1d!#3,-7ZS9d!#3,%W!#3,VT!#3,C!w8D!#3,'e!zi%3S9f!wB&fQ!za%!z^99dQ9e!z9-3S9g!s_&g!w{&!s_@F!sZ%h!sZ&h!sZF!y3$3S9i!sZ&i!sZ1!#3[-jeQ9jeg038eS9k!w&&V!w&WS!w&D!&ej'!s0$!w&%S!w&+S!w&-l!#4022BQ9T!#[F$!s=0!&_,%9W!sB6F!s=84n!s=%!#4o-mO2S9neQ9nQ83g03:4S9o!#p&%UQ9eQ54g03;BS9pQ1xg03<NQ!$8n$1LQ5dO1S9qO3S9rQ20O4S9sO4S9t!#@Z%!~9&=O2S9uQ1!'PG'9qO!&rP$S9v!#W|5T!#W|&wO1S9xQ!#W|+w!s>%y!#VL~!#VL00!#QBMQ!'+`16<O2!#~'+!#ElIz!#VT&!'2O%!&v%$!sq$!#Ef7{!#ZJ/ZO3S9|!#@B^Q9xQ!w#J!&}y-!w3+4<Q!$'W`!'/RK!w319qO2O3!&zdO!w9'}!#Zg+!&z9&!z`+!w97~!#Zo/]O3S:!%dw-J!w?RO!s+$!$%61!#5-+2WQ7sQ9e!#po$:!xz'!ty%Q:!tz-O2eg03=ZS:2Q9eQ9rO2eQ1xp-0Q57Q!}w$Q9sO3S:3g03>eS:4!~H/4~!sJ05O4Q!so%:5O2!$Je,101eQ9teQ1nO4g03?oS:6!so/!#Bz$!sr$O2S:7Q9sQ1|Q:7O1O3S:8O4S:9eQ:9g03A>S::p,2fxQ1Qg03BPS:;Q4sQ1zQ1xQ20!s/&42Q1|Q1x!si%<O3S:=!sA$?Q8lO1Q7uQ8l!$#x$1|!s<'!sS%>Q8nQ9QQ:8p+04X!#8%PU!#8%4S:?Q6^!#8&+U!#8&'U!#8&'U!#8&'UO1O4S:@Q6bQ1!&Ht%4VQ1pg03ChS:AQ78Q6HO1S:BQ1zQ8lQ6e!'e?%!s4+!+u9':C!s<&8Z!sE,4nO1S:D!s7-oO1S:E!s7-pO1S:F!s7-qO1S:G!s7-rO1S:H!s7'~!s/&77!s/'3!s/';!s[,6i!tt/6j!s40k!s40l!s40m!s40n!s4+8\!s/']!s/'_!s/'`!s/'a!s/'d!s/'e!s/'g!s/'h!s/'i!t6-y!tD0z!s40{!s40|!xd%!yZ$3!s$IS:I!sA=JQ1|g03E7S:K!#H[$72O1S:!#Ki&!#Kr'!#Ka'!#KP'9OQ!#>O4!#dw$8q!y&%M!#>\<!sB8F!s=84n!s=9o!s=9p!s=9q!s=9r!s=9s!s=86f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9!v`96!v`96!v`96!v`96!v`96!v`:t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!#Ex+!s$cS:!|W%pQ9rQ1|Q9p!#8c$OQ1|!#:D%9pO!}C$P!sF'Q!#:_$!s%%8l!#Va$:QQ4wO2S:RQ8lO2S:SQ54Q!s4$!s/$QQ4wQ54!sV%!#GI$O4Q4oO4Q73O4Q1|Q:S!tJ%TO9S:UQ81Q3fQ51g03FCS:VQ3j!$9f$2S:W!sz$!s9+Q!sU$O4S:XO2Q1cQ:Wg03GRS:YQ1QQ!#;x$42Q:=Q:>g03HYS:ZQ1m!#;@%!#H-$:?O2Q:8O5Q!$:w&8Q:XO3dQ43g03IkS:[Q16!$aG$!&MN$1!$'|$6f2O!$O:$!$?J%Q58f3f2O2!s/%1O2O3S:\!#Ac$!sI,!#pN$!s/$0O2!sc&6f3O1!sA$!$at%S:]Q:\!sB&4O1!t$$!sB&g03JI!&8v%3f0n20!#?n&12!s-%0i2R2b!$LH$Ri2S2b!'SS$S!s+$NS:^Q!uM4:]pB112R!s+$S!s+$NS:_f0Q1<Q1oQ1vQ1mO1S:`!$QO&mO!%xU&58!sK%!uO$Q1<Q:`O2O3d!$FW%DS:af4f3!u&&!'b=/g03JmS:b!#Py%Y!#PyVVO!#?v5c!#P|1!sK$a!s0'!#?x$V!#?x'V!#?x$d!#Q#$:eg03L8S:fQ:UO1S:g!xU%GQ1w!ui$xQ!,kQ$3MBS:hg03NPQ8ng03O^O2S:iQ:gO2O2Q20O3S:j!$2E%!$gO'!'2M5!v%%PgS:k!#De%WQ:eQ:UO4!$jj4!'4H%4!'4H4vQ7sQ!u5$R1S:l!u5&mO2O1g03S9S:nQ:e!sb$g03TFS:o!sJ&pO!&Z3&O!$mx/!$lD/!wn+Z!wnWW!wn7q!wn2!'0a'!s0$!wn%W!wn+W!wn%r!wn&sQ!wa0!w05!%mW%S:t!w32Q!w-+XQ:s!w-:!%oP%4!%o2$S:u!w15sQ!v|%Q:nQ:s!sv&!vj9!$p-@!+De%4!+DG$S:v!t:-6I!s@,!uc&!$nb=!+Da>4!+Da%S:w!v//!xa1f0!x]3\!x]WYO!#[HBY!xZ+Y!xZ+Y!xZ+Y!#[H+:x!xWC^!uN'y!xW<ZQ:x!xW:\!wC&Z!wC&z!xW5x!xW/!y4&!xW4!vS0]!vSWZ!|27{!vV2Z!vV+Z!vV+Z!vV+Z!|2%|!vY&}Q:gf1!vY51r!#:D$S:~!vb&_!s5$;0!#4H3!vb,[Q:}!vb:!'6Y%4!'6;$S;1!vb+1!vb'}!vb/}!sv&!vb1!|3A!+Gb%4!+GD$S;2!|34!+G^I4!+G^>4a!v#%3O3S;4!|6@!x[+_!x[W\!|0D!'1e'!s0$!xX%\!xX+\!|0,;5Q:gf3!xU86!uE%6!uT&b!s5%7!xU>^!uL&`!uLW]!uLD]!uL+]!uL+]!uL+]!uL-8!z':`!xw&^!xw&9!xw+!$O&&;8!z'-;8!sS%!z'4!vJ47!v;%:!vJ&c!s5%;!vJ>_!vJ&a!vJW^!vJD^!vJ+^!vJ+^!vJ+^!vJ-<!vJ:!'7Z%4!'7<$S;=!vJ+!$PW&;<!vJ/<!sS%!vJ0!}MA!+Ls%4!+LU$S;>!}M4!+LoI4!+Lo>!'Wg$S;?O!%9uA!x@19!s\%@Q!s_3!x40!}~'d!x4Wa!x4Da!x4+a!x4+a!x4+a!x4-A!x4:d!w&&b!w&&B!w&+8!x4'A!x4/A!sS%!x42!uh-c!uh&e!uhWb!uhDb!uh+b!uh+b!uh+b!uh-C!uh:!'7\%4!'7>$S;D!uh+!$W`&;C!uh/C!sS%!uh-!ztA!+PC%4!+O}$S;E!zt4!+P?I4d!zt?!+P?F!w[+e!w[&g!w[Wd!w[Dd!w[+d!w[+d!w[+d!w[-F!w[:h!vS&f!vS&G!vS+<!w[&!u7%h!u7We!u7De!u7+e!u7+e!u7+e!u7-H!y1/H!u%%!y10!uP3!'80%4!'7j$S;I!uP+=Q1v!#h]$;J!sH,O3S;K!$yX+!su$!s[3!v,+i!v,Wf!v,Df!v,+f!v,+f!v,+f!v,-LQ:B!v,+L!u<&|Q:K!zw%!v2:!%p]%4!%p?$S;M!uU+>Q!v&%!%pY&!{E%e!|2$;KQ:^Q!#V:&6IQ;J!#V2%6H!#V216I!#V2';J!#V2/!|u'i!sM$HQ1ng03UOS;N!s7%O2dO3Q;JO3Q7@Q1=Q;J!sV$!u93l!u9&j!u9&O!u9+@f0!s?,O3i2T1b!x<$Tf1Q6If0O6!su5!+XS%4!+X5$S;P!su+?!#3;%!+XO&g03V2S;Q!#40=!#oa&!'99$S;R!#403!'9SI4!-Ey$;S!#43:o!#;K$T!#46<f@Q8!xp'!vC/!tW&j!tW1@!tW0rf@Q1tO2S;U!ta,i!ta%VO3S;W!td01rfB!t^%X!tm&n!s5%Y!tm1S;ZO2S;[O2f0!tk$!tF%;[g03VLS;!|h$lf@Q1~p+04gf8Q43O6Q83Q;WQ;Zg03WnS;]!y4$U!}F0l!}FWi!}FDi!}F+i!}F+i!}F+i!}F-^g03XLS;_Q:J!vZ&`!}V$;Vf<Q1tO1S;a!|D$=Q;VO2O6Q;W!{P'S!vd$cQ1=!#QV$!tm%!-Kf$;bO!%<d$T!sd'SO2S;c!wB&;SQ;SO3eQ1rfA!tG&df0O6i2U1A!}1$U!ws%f:f1g03YVS;ef1Q1~Q1~Q43f0O5O2i2V2Hr!t6$V!s+$0S;f!$6p&i2W3Hms!ss$W!~+%i2X4__rc!s4$X!sX$Wi2Y4Hinv!s4$Y!%1a$n211100001012!#c\%!sF$Di2Z3Hf!tA%Z!sSE[2H!-J{$[!sRC!{e&!sL&0!sL-122000i2\1e!u-$\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!uy%`i2a4Hsc!%;=$ai2b4Hsc!$%T$b!#@15!%LI7Q4!%LJ+!%KG?!%JK-ei2c3Hlo!s6$c!#3D$!%N4,NO1O2g03ZgS;gQ1x!%ME+OO!%ME%;hQ2!+#i+!yZ$xQ6A!vL%Q20O3!&gr&d!#i5$O1S;i!}{%!s@,1f0O3O1!se,!#i{$2!#Vh'S;jQ;i!sF,!#jf$!sF,g03[C!tC%!#ig8!uX$!%;V%!t}&;jpB1!s;$1122!$KI'!%Op$!$5x5!+0Z&;kO1S;l!$5x+;k!s>%m!$Nl~!$Nl+!$1W?7h!$`h/S;n!$27&g03[d!swU3zQ7OQ3w!sw+oO6!$2BBS;p!uQ$HQ6Ef0O2S;q!xW'!&gD%3\H!#7o'!#7u&8S;r!wL+ZO1f;!$Ooa!$T-$DO!%0Z$xQ20Q;hO3Q2q!$/L&x!#Iw@U!#<m%S!|J$!}'3f1!%V$5R!%\<&!%U}C!t#,!#=TDR!#J^>W!#J^B!s-$TQ!}y&V!}g7D!}g/1Hf1f2O2S;s!}_&1Hf0f!&k\&!sU$!}W5tQ;s!sF,!}W6\e!}WSt!}W8Q!w%$!}W6Q!}W'uO1S;v!}W-u!s>%w!}W~!}W-!}&,!|iA5?!}b0!$Y:F;qQ1HQ5<f1!$;l0!v;+[O1f<O2S;x!|I_S;y!|L76V!|LOV!|L&T!|L<!|15!sV,!{{ES!{{?X!{{J!%;t%!%:A&RQ8XO3S;zQ!%YX&!%:;,5Q20Q!%X~%;O4S;{!s@/g03]ES;|!%YE%!%Yi%;}!sd68eO4S;~Q!%;2+<0O3S<!s0$2O3S<3Q!%Ya'R!%Ya/QO1!s0,f:Q!%Y\-!sB$!%Y\0R!%Y\/;vQ!{jV7PQ!%U@,[O!%U@'!yrY!%TV+Q!%SN%Q!%T3'Q!%T3:Q!}w$<4!$}d+!sc'S<5!#]N$!sC4YO2S<6O2Q7[Q<4Q<5!s+$6Q7\!s/$4!%Sk%<4!%SkA!%SD'!wB0!%SD/!tm$!%SD$Q!%O?%!w2NbQ7dQ7eQ!%N$0!$IH'!s%/!#7_&!s%/zQ3ig03^7S<7g03^cS<8!$YF$_LS<9!s1%`5!sR$MO2S<:g03`^S<;Q1dQ4r!uu$!sY$Q!s9%!$A0&2!s6'BO!zS$<O3g03aGS<=!$Cx$3!,~W$!'/b'W!sw$!s+4!+Ho$3O2f6!'0-&O4!s202!sV64!sV=O4f!t<2!s@%f6!sh06!sh1!sj%!t645!t6?O4S<>!+Jep8!+JeCZ!$qO+6;!$qO,S<?!%R]B!$~eWw!t>$yQ1dQ5g!t>+!u6;9O6O7S<@!tY~!tY$4`!tYD:!tY%A!v4~!v4%X!tYD;!tY%B!tY~!tY$19!tYD<!tY%C!tY[|!%#dGY!wj$DQ4Z!$Yd'S<D!$y4,7jO8!s$,!$UkEAi2d4__x!#:L$di2e4__x4!s4$ei2f4__x5!s4$fi2g4__x6!s4$g!s+$9i2h4__p!#=o$hi2i4__p!sr%ii2j4__p!sr%ji2k4__p!sr%kS<E!#6cEGf6Q1Hf1!}H%2S<F!#:A'f6O2S<Gf8O2S<HQ1GQ<Gf:O2S<I!s3&<O2S<J!s3&>O2S<K!sd,5O2Q1Hf5!,-a$f!'HN$<L!#:s%GQ31f6Q!%[Q-!s+D!+T80d!s+$e!s+$f!s+$g!s+$9!s+$h!s+$i!s+$!#Rn$kS<Mf0Q2~Q37Q3;Q3EQ69!%p8+!%nw'!%p~&!#^[$!&0%+Jp!#ym$fHp+02Fp+02Np+02Rp!+<y%4[OA!#?#,!$ZXg!%\h+!%\`-7qQ!%\S'SQ1v!$Zu&D!$Zu$<N!%Z{-Q!%Zl+Q!%Zg+9DQ73O2O3!#D`%!%Z^0RQ8X!%Z^/;zQ79Q<2f6!sp&8[Q!%IA'!%ZV$S<O!%ZY/!sj%9!sj0;{Q<1!+Z-$!sd&;!%ZT$8X!%\F$<P!tV5;{!sj1}Q<0!#CyY;pQ;rQ!#Jb`!#Z|'Q<PQ<OO3O1!u$4}!u$1!#G8'Q;yQ1HQ8fQ!u_8~O4eQ!%]3$;z!%]3&O6O6!%[i+!sO$!%\C'<3O3O4S<QeQ<QQ!%],1SQ9DO3!sS&;~!s/'!#I/&;{Q80!#fK$S<R!%\w0SQ9DQ<RO4S<SeQ<SQ!%\r1V!%\r$<T!%\r=V!%\r$<U!%\r$<V!sG6WO2S<W!%\r2<X!sQ6ZO2S<Y!%\r$<Z!sG6_O2S<[!%\r$<\!sG6cO2S<]!%\r$<^!sG6iO2S<_!%\r$<`!sG6oO2S<a!%\r$<b!sG6sO2S<c!%\r$<d!sG6xO2S<e!%\r$<f!sG6{O2S<g!%\r$<h!sG560O2S<i!%\r$<j!sG65O2S<k!%\r$<l!$zZ$<mO2S<nO2S<!u:$pO2S<qO2S<rO2S<!u,$tO2S<uO2S<vO2S<wO2fkQ83Q<VQ<wfg!s1$XQ<vfc!s1$ZQ<uf_!s1$\Q<tf[!s1$^Q<sfW!s1$`Q<rf!yP$<bQ<qfO!s1$dQ<pfK!s1$fQ<ofG!s1$hQ<nfC!s1$jQ<mf?!s1$lQ3bf>!%\rI!zJ$Q7sQ9lQ6~!%V#2<U!sD,!%[94!zA$!sD&77!sD4Y!sb-!%[-3<[!sD-!%Z~3<]!sD-!%Zi3<_!sD-!%ZY3<a!sD-!%ZQ3<c!sD-!%Z43<e!sD-e!sD4g!sD-!%Yy3<i!sD-!%Yi3<k!sD-!%Y^G<xeQ<xeQ8kQ9l!zc%8nO3S<yeQ<yQ83Q!%RO$!%R-$!%Qk7T!#9W$!%Qk,TO!%6/%<!s'$|!{N&}O2S<~!%Q^-!$t0L!%:[3Q!$uS~!$uS/!tI/95Q!%Nd1ZO!%Ndh<~Q!%Nd+!tjY9Q!%Jx2^!tka!tW[<Q9=f0Q!%Gc,^!vDhyQ<}Q!%Gc+!yS]!%Gc3<!vG~!vG>?Q!%DT5<!vJg!}'$!s/$zQ<{!vJb1H!#H0+Q1OO2!s5,p+04[!v[~!v[<!#MU1!#]==Q<7!#\X&9!s+$:!#\Q%4!%#/$<<O3Q!#\L9!#Y~D!#XmD!#W\D!#VKD!#U:D!#T%\!#U#8=O6Q!#Sa/9A!#SaR!#SY$!#SQ$!#SI$!#SA-!#S9$!#S1$!#S%$!#Ry$i2l4__p!#Sm$lS=0!xXH<FQ<HQ<IQ<JQ<KQ1Gf@Q<L!%Na$6Q8{!#Q~~!#Q~-!s+$lS=1!|E&I!|9,O2!#R>~[OB!};_O!%KG:Q9CQ9e!%Il$=!%Y8%=2!%IC:e!%Il$=3!sO&3!sO>1O2S=4!sO&4!%Il:e!%Il$=5!sO&5!%Il5=6eQ=6eQ9JQ9eQ9QO2S=7eQ=7Q!%H9:!$jVC!%H9&=8!tF&8!%@N%S=!xj%!%H1<!t&F!%H1,=:!t/&:!%Es&=;!t/%S=<!t2_!%H%$==!t,&=!t,+>!t,'?!t,^!%H%%=@!t,&@!t,+A!t,'B!#C}$=CO2S=DO2Q1dQ!%G|'V!%FZ%=9!%G%,=<Q=D!sM$c!tM,!sM%;!sM/?Q=CQ!%Gw-!sM+>!sM/B!%Gw2!sM+A!%GwCQ9dQ:!%FD'=!%RM%=E!%FDB:!%FD0=!%R]%=F!%EhB:!%FD'=!%Rh%=G!sZF!%FD%=!%Rs%=H!%FD;=IeQ=IeQ!%F?'X!$>l%:?!$>-$:@!$=\$=JQ9mO2S=KeQ=KQ83Q!%Cn'WQ:eQ9sO4S=L!#?F%9uQ!%By7!-3[%S=MO1S=N!u'&2XQ=M!s>%O!#AeTzQ!%@S1!%jXb=NQ!tVJ!%@P?Q9}Q!%>&1_!th0!#bMg!xi,!#b0$:!%>#%=P!%>#0=P!%>#/Q:2!w|$!%=z,:3Q!%=g'!$w7$!%=Y%:!%=Y8=L!%=Y$Q!%=T'!s\%8O4S=QeQ=QQ!%=1+Q!%=+7!s/9!%=>&O3S=R!s,%SQ!%<u1ZQ:qQ6^Q:r!%;_/XQ1pQ!%;Z%OO1S=TQ:J!$Oc&Q:LQ:NQ:OQ!%'r,:TO9S=UQ<RQ3fQ!%&W3!s@$O4S=V!$39$:WQ!%&R1!tj%!%&M5q!%&M4=V!%&M$Q!$~c<!$k,+[!$I-VXO!$I-B!,#>'!s0$!#6$$X!#7l'X!$I-+=WQ:fQ=UO1S=X!$~S7Q:hQ:iQ=XO!$~?'=YQ!$vm0Q!$_n-YQ=WQ=!$Yc+!$xH/!#WJ$=WQ:l!tD&Z!$Tt&=W!sd%:o!s@&[O!$}XH:xQ!u20=YQ!$v4B!tm/!$ur7!te,!$ur&!t]:!$3Z5!$s0,0Q6Pp!$sJ'O!$3&C!,&_9;!w<$\!$2|<f!${$3^!yoW[!yoD!,$$'!s0$!yo%[!yo+[!yo-]!w[4!uE+!#dB$`f1O2S=^O3S=_!wu<\Q=]!wu/!$7W,!'fl%4!'fN$S=`!y~5]!x7-=]!sv&!x73!vV&;5Q=X!$yO,!u$+:~Q;3O!$k1<]!sa$!tq,!$wl,!$xx&;5!tW-;5!s\%!tW2!y`7=!y`4!,#qI4!,#q9;;O3S=a!y`@:bQ;<Q=X!$v|,!v&+!$vs'!,gN$=b!v6>`!zI&b!zIW_!zID!+~f'!s0$!zI%_!zI+_!zI-c!yW:!'ck%4!'cM$S=d!w4+!$vs&=c!yW/c!sS%!w~4!vA2:!$qP@a!v5&c!v5W`!v5D!,#?'!s0$!v5%`!v5+`!v5-e!zs0!$u:+!$vD&=e!us/e!u2%!us0!zq7D!zq4!,#nI4!,#n>!,MU$S=fO!$v&C!wO,@Q!sV3!wO0!%jQ&f!wOWc!wOD!,#;'!s0$!wO%c!wO+c!wO-g!z^:!'b]%4!'b?$S=h!vy+!$uy&=g!wi/g!sS%!wi2!uh-eQ;F!xc0!$s%+!$t1'F!#4X-F!s\%!sx-!xa7I!xa4!+~vI4!+~v>4k!$soNgQ;L!uQ0!$lI+!$r#0j!x\Wg!x\D!+~j'!s0$!x\%g!x\+g!x\-i!wy/ip+04h!w#1!u6%!$kO+!$qe$OO1S=jp!$kW,S=k!$qe2!s[2!uk+k!ukWh!ukD!,#p'!s0$!uk%h!uk+h!uk-lQ=T!uk+l!u<&!$qe8!$ks,>Q!uh%!$ks&!xy%!$qK$=k!$qK/PQ=j!$qK&OO!$qK1P!$qK'=j!%HW0=m!zT'!$qN$OQ1nQ!$qI%O!$qI$=jO3S=n!$hz%=j!sT$!}a3!']v%4!']X$S=o!u:+!$qL%!']q&!wv$Tf1Q6P!$qG,!$p8,?!|Q&!$p8'!$q$?o!tF&!/AG$S=p!}A4m!}AJlO1O1S=q!}D:51!}DA!$p}-!ut/!tT&!'`h1!$p}/;UQ;bO3S=r!tH0!$p[&50!#8I$s!tK1S=tO2S=u!$p[1=uQ!$pV$n!$pV'i!$pV,=rQ=tQ!$pQ7n!|2Wk!|2D!,,F'!s0$!|2%k!|2+k!|2-vQ!$pA&bQ!$p:+bO2S=wO6Q=r!zA'q!x&$c!$p=1!'BT$!$p:0=q!{q&!s\$=qO3eQ!$p,$!{f$UQ!$oK+!s7$!$oD%!s+$!$o<%!s+$Y!$n3GZ!sLH!$o#c!tl$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!$cn+Q!':p&=x!ut+DQ6U!s3-!$nwJ20!$nwWm3Hh!#oT$mf0O1n200212T!uR%2!u[$!s'$i2n2b!uZ%n!s+$Ti2o2F!-SL$o!}v$2;Q6@O1Q6S!td$x!xP$!$^0$Cf0Q!}O$3f0!xr$x!$pz%!}d%!s9,2!sN&2n01!tU%!$]g$!t@$!sw/Q6S!sx&!$_1LQ!#4D%O!v&$!vc3f1!'?w5NO!$qX$!$hr5N!$hrK!wT5O!#5TIN!#?o>S!$`'J>!st&!'I#&Q!'L=&!s>13Q6JO2!ur,M!sU'!'L6$!sX/!v5&!%7`AT!w6&R!w69!vs-=x!$lXHR!vVJQ!vV?V!#CGC1!uc0!$wL%3S=y!$BD%7}!$c_,5Q42Q76Q77!$c7,=z!sE0!$cV2={!#`$'3S=|O3S=}!$c2+Q!$c2/PO1!s0,f9!$c2/!sB$!$c20Q!$c20lQ!$vOU!$c20Z!$c2lP!$c23P!$c2:P!#k[$~!$7'+!sc'S>0!#J_$!sC4YO2S>1!$c2$=~Q>0!s+$1Q7\Q=~!sU$fp-0Q=~!$c2J!wB0!$c2/P!$c25!w2M!$c2A!t5$!$p?To!$V4+!'/}P!yV$f0!{L%>2Q!'/LB]O!'/L%>3!s8,!'/L$Z!'/LZ!s+$!$QLYRQ!$QL$8Y!$QAA<P!$Q99QQ7t!$Q9/7}Q=zQ=|f5!$N@+!',h%!'+t%7t!$QD,>4!$NX1!sw$=z!sw1!~T+f!%n$&7xQ>4!$R#/!s_%{!$NZ+7}!$NZ&!''A1!$NV'=}O3O4S>5eQ>5!$NV%;!#4/&=!$pm&=zQ7~O3S>6O3S>7!$NA0RQ8XQ>7O4S>8eQ>8Q!$NA1U!$NA$>9!$NA=U!$NA$>:!$NA$>;!sG6WO2S><!$NA2>=!sQ6ZO2S>>!$NA$>?!sG6_O2S>@!$NA$>A!sG6cO2S>B!$NA$>C!sG6iO2S>D!$NA$>E!sG6oO2S>F!$NA$>G!sG6sO2S>H!$NA$>I!sG6xO2S>J!$NA$>K!sG6{O2S>L!$NA$>M!sG560O2S>N!$NA$>O!sG65O2S>P!$NA$>Q!$$r$>!wt$!wU$TO2S>UO2S>VO2S>!wH$XO2S>YO2S>!w+$[O2S>\O2fjQ83Q>;Q>\ff!s1$=Q>[fb!s1$?Q>Zf^!s1$AQ>YfZ!s1$CQ>XfV!s1$EQ>WfR!s1$GQ>VfN!s1$IQ>UfJ!s1$KQ>TfF!s1$MQ>SfB!s1$OQ>Rf>!s1$QQ3bf=!$NAI!zJ$Q<N!zI1>:!#MT%9D!$N95><!sD,!$N94>>!sb-!$N93>@!sD-!$N93>B!sD-!$N93>D!sD-!$N93>F!sD-!$N93>H!sD-!$N93>J!sD-!$N93>L!sD-!$N93>N!sD-!$N93>P!sD-!$N9G>]eQ>]!$N9$D!z[%8nO3S>^eQ>!yP$!$N9CS!#6L$_!#=o+S!$N9&>`O2S>a!{F&!s'$c!&xq@!%$i$2S>dO1S>e!$'x+>d!s>%f!$Do[!$'x+!&b?b>eQ!tVV!$Nu4!tVb!$Nu'>cQ!$Nu'!tjZ!$Nu4]!vC~!vC>!$Nu4]!vDhyQ>bQ!$Nu'!tkY!$Nu8;!vG~!vG>!$Nu7;!vJg!}g$!s/$_Q>`!vJb!#EE-p+04Z!vL~!vL=!#Hkb!&knH>2Q!&kd9]!&kd}Q9CQ9l!$GC$>!&]G%>g!$Fr:l!$GC$>!&]<%>h!sO>1O2S>!&]1%>i!$GC:l!$GC$>j!sO&j!$GC5>keQ>k!$GC$l!$GC$>leQ>lQ!$GC:!&KmC!$GC&>m!tF&m!$GC&>n!wD$!$GC<!t&F!$GC,>o!t/&o!$E5&>p!t/%S>q!t2_!$GC$>r!t,&r!t,+s!t,'t!t,^!$GC%>!-m1%>u!t,+v!t,'w!#=/%xO2S>y!$GC1U!$E~%>n!$FM,>qQ>yQ!$GC-!sM+p!sM/tQ>xQ!$GC-!sM+s!sM/w!$GC2!sM+v!$GCG=J!$GC&>z!u]&z!$GCB=J!$GC/>{!s_&{!$FgB=J!$GC&>|!sZ&|!sZF!$GC%>}!sZ&}!$GC;>~eQ>~eQ9kQ9e!$F}$?0eQ?0Q!$F}-VQ=J!$F}$?1!$F}A!/U|%S?2O1S?3!#B'+?2!s>%4!$F}e!$__b?3Q!tVJ!$F}R!$fn0!$F}w=J!$F}$?5Q6<O2S?6!$G$'?5!$G$3=J!$G$;!xD$!$G$&!s1%!$G$3?1!$G$2!s\%8O4S?7eQ?7!$G$:42Q:<O3S?8!$FW2YQ:cQ6^Q:d!$FW/W!$FW,KO1S?9Q!&Vm'!&[3,!&Z~4!&Zv'!&Zn'!&Zf'!&Z^'!&ZVF6eQ6hO1Q!&WM=?:!$H8D?;Q>7!$H87!s@$O4S?<!$H8:!vK%!$H85c!$H84?<!$H8G:sQ:fQ?;O1S?=!$Fb>?=O!$Fb'?>Q!&AZB?;!$Ds+!&A@8l!tD&?!$%q&!&AH'o!s@&@O!$FbH=WQ!u20?>!$HQC!tm/!$HQ7!te,!$HI&!t]:!#n{5!$G\/6Lp!&>j'O!#n1CY!#n1/!$Hx0!u{1!$FT-:}!uw4!$G70!uw0[!sV$!uw,!$Ha/!wf&}!uw-!&<k&!uw4!wE']Q?=!$DJ,?>!uO&:~Q=^O!$9Z<\!sa$!tW,!$E{,!$DJ&=]!wP/!$E{%!tW2!$6t69!wH4^!wHJ]!$DJ97!#rJ4S?AO!$DJ28Q?=!$DJ,!v&+;6Q!&8gA;<!w[0!$F\+!&:C'<!v&-!&6w&!v&4!tE2:Q!$E]A=c!wI0!$Cm+!$@x'c!wI/!$Cm%!tE0!wG7B!wG4b!wGJa!#vt>ff1O2S?B!wS7C!|'1!u|/@Q!sY3!u|0cQ;C!wC0!$C-+!&6-'C!wC/!&3D%!u|2!$Au/=g!vv0!$@,+!$?3&=g!vv/!$@,%!sx-!vt7G!vt4f!vtJe!vt?j!vt%D!vt7EO!$?97fQ;H!vQ0!$@v+!#dL&;L!vQ/!&,]%!uW0!s`%!$?s+!$=c$KO1S?Fp!&,F,S?G!$=c2!s[27sQ=iQ?9O!$>z1!$<5:!$>J+>Q!t:%!$>w&!ux%!$<5$?G!$<5/LQ?F!$<5&K!$<52L!$<5'?F!&-Z=K!$<2,K!$<2$?F!&-U'?F!sQ$!tr%!$;=+!$;m%!$;<&!v$$Tf1Q6L!$;m-!$>Y+?!y3&!&'N'!$;m4!$9},!ya'!+sgA;b!yU5!$9n2!#:A-!&,:/!uB-!t<&!&-k1!$;;3SO3S?H!$;;2!&-S2S?IO2S?J!$;/1?J!$;/%mf@Q1!1L,'}O3S?K!y0$!$;=,?HQ?I!$;=8m!$;=VjO!$;=Bj!#S1'j!#S1'j!#S1'j!$;=+?LQ;_Q?:!&'B$?M!{E$;SQ;aQ;cO6Q?H!&+T&b!wl$c!$;=$=q!y;'Q=w!v['b!x0$!$;%1!v}$f:f1Q;ef1Q?K!&'~-!si$!&'x&?N!#RT&!sa$!$;S~!$;S~!$;S9i2p2L!s|%p!$9=&=yO1Q!+RG'!+O]&!+QV/!s;+1HQ5<!$'[/6VO3Q=xQ!+R01R!sX7!00Z%!$4t>X!#Lu%V!|E$!}r-!$4t'!%q78V!#8nIU!#8n>Z!$4ZE!#py/!vG%!%qE0UQ9eO3S?O!$4d+!$4N'!%ph-42!%ph-?P!$4R,?QO3S?RO3S?S!$4W+U!$4W/TO!%Ae,f=!$4W/!sB$!$4W0U!$4W-S?T!%7yY!$4Z0^!$4ZbS?U!$4]+T!$3x&?V!$4`+T!$4`-!%DS2!sT%WO2S?X!sF8YO2S?!s'$ZQ7[Q<zQ?W!s+$YQ7\Q<z!sX$!%p`$z!$4TJ!w?0!$4T/T!$4T3S?[!w/O!$4Ww!']hF?!%d<&?\!$5+Z31f0!$H+$?]!$5%CaO!$5%%?^!s8,!$5%$^!$5%~!$5%:VQ1vQ?6!%_<?=J!%_<3S?_e!~W1Q74O4S?`!$46&?OQ=zQ?Rf9!$5//9e!$5/'9e!$5/,?a!$5/1!sz$=zO4eS?b!sz,;}Q?Qf4!sz43O2S?cQ!sm9;}!sm$d!sm,!#3{+!+;t$?c!so&8eO2S?e!$7[/!sj$?P!$6%+?!x/$f!%]^4!'=2&!$6-$?SO3O4S?geQ?g!%]^2VQ=JO3S?h!sV&?P!#6$+>6O3S?iO3S?j!$6>0VQ=JQ?jO4S?keQ?kQ!$6>1Y!$6>$?l!$6>=Y!$6>$?m!$6>$?n!sG6WO2S?o!$6>2?p!sQ6ZO2S?q!$6>$?r!sG6_O2S?s!$6>$?t!sG6cO2S?u!$6>$?v!sG6iO2S?w!$6>$?x!sG6oO2S?y!$6>$?z!sG6sO2S?{!$6>$?|!sG6xO2S?}!$6>$?~!sG6{O2S@0!$6>$@1!sG560O2S@!+u1$S@!w;665O2S@4!$6>$@5!#om$@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2fnQ83Q?nQ@@!$6I$?pQ@?!$6I$?rQ@>!$6I$?tQ@=!$6I$?vQ@<!$6I$?xQ@;!$6I$?zQ@:!$6I$?|Q@9!$6I$?~Q@8!$6I$@1Q@7!$6I$@3Q@6!$6I$!u3$fA!$6>I!zJ$Q=P!zI1?m!#\w&e!$6>5!z9$!sD&!$6>4?q!sb-!$6>3?s!sD-!$6>3?u!sD-!$6>3?w!sD-!$6>3?y!sD-!$6>3?{!sD-!$6>3?}!sD-!$6>3@!''2+!$6>5@2!sD-!$6>3@4!sD-!$6>G@AeQ@AeQ8k!'+'%Y!$6>$@BeS@CQ@!xS$!$6AC!/g/$@D!#?_+W!$6A&@EO2S@F!{I&GO2S@HO2S@IQ!$6D=!,qp$2S@JO1S@K!#s?+@J!s>%L!$6De!$3#b@KQ!tVV95Q96Q!'Qx/!$&iUS@!+F/$wQ@HQ!$6:'!t`Z!$6:4a!v9~!v9>!$6:4!tWbO4S@N!v>$yQ@GQ!$6='!tnY!$6=8?!vJ~!vJ>!$6=7?!vMeOQ83Q!}f$!s/$DQ@E!vMb!#F\-p+04!%cMaS@P!t_Z!#JWW!#J&,!$6CH?]!$6C:a!$6C~9CQ:s!$6C$@Q!$'q$@Q!$5r9:s!$6C$@R!sO&R!sO>1O2S@!'v&%@S!$6C9:s!$6C$@T!sO&T!$6C5@UeQ@UeQ9JQ:s!$6C$@VeQ@VQ!$6C:!'7lC!$6C&@W!tF&W!$6C&@!'vZ%!s|$!t&Z!$6C,@Y!t/&Y!$45&@Z!t/%S@[!t2_!$6C$@\!t,&\!t,+]!t,'^!t,^!$6C%@_!t,&_!t,+`!t,'!$LL%@!s'$c!$6C1Y!$4~%@!'w2-@[Q@cQ!$6C-!sM+Z!sM/^Q@!$5t'`!sM0]!sM/a!$6C2!sM+`!%V`Hx!$6C&@d!u]&d!%V`Cx!$6C/@e!s_&e!%V+Cx!$6C&@!'w;%@f!sZF!$6C%@!$@m%@g!$6C;@heQ@heQ9kQ=W!$6C$@ieS@jQ@iQ!$6F-ZQ:x!$6F$@k!$6FA!0^a%S@lO1S@m!#B,,l!s>%n!$6Fe_!#;NbmQ!tVJ!$6FRbO!$6F~!%VE$x!$6F$@o!%VE0@o!%VE4x!$6C;!'Du$!%VE&x!$6C7@k!$6C2!s\%8O4S@peS@qQ@p!$6F>=O3S@r!$6F2]Q:{Q6^Q:|!$6F/[!$6F,MO1S@sQ!$4eF@tQ?j!$4e7!s@$O4S@u!$4e:!tj%!$4e5{!$4e%S@v!$4h,@u!$4hG=]Q:fQ@tO1S@w!$4h>@wO!$4h'@xQ!%MfB@t!$-O6!%ML,:l!tD&yO!$-W1:o!s@&zO!$4hH;5Q!u20@xQ!'Dr0!tm0]!sV$!tm,!'FP/!#}J%5Q!te,!%Mb&!t]:!$0FCNp!$0F-!$/S1!u:,<!u:4!%MZ0Q!$/N3!u:/=!u:5<!u:/!$/N%!u:4!xt'cQ@w!$4',@!%+_$!$4'$bO3S@{!$/c@!x]/!$/c+!$4-'c!tZ-!$/c&!tZ2!$/eC!vf$!$/e'!$-f1:bQ;AQ@w!$3;,!u:+;6Q=fO3S@|!$-y@!vn/!$-y+!$3>'C!vn/!$-y%!u:4!tH2!'FR&!-&Y%S@}!tQ<dQ=g!ve0!$/R+!$3J'g!ve/!$/R%!tQ0!$/TC!vc$!$/T'!$-U1!u10@Q?DO3S@~!u$<gQ;L!vS0!$-{+!$2N'L!vS/!$-{%!u$2!sx-hQ=i!sx0!$-^+!$2N'i!uz/!$-^%!sx-!ux7O!ux4j!$'kAVO!$:Y4Y!$265A0!$268jQ;^!u?0!$+$+!$26&?!v9/?!$+;%!u?0!$,x2!$26$MO1SA1p!$-$,SA2!$261!s[37sQ=vQ@s!vV+v!sf&!$26&SA!tE3!%Cl+>Q!t=%!%Cl&!$29-A2!$29/NQA!#uJ&6M!$292N!$29'A1!$29=M!$29,M!$29$A1!$29'A1!sQ$!tr$!to&p+05!/EX%4!/E:$SA4!u4+!$2S%!/ES&!vE$TSA5f1Q6Nf!'9f650!ss&n!ss&6!ss+?!yU&n!vK'!%G_>5!,y9%5!,xs$SA7!zE35!,y5I4oO1O1SA8O!%G_9!,y89SA9!$3M6!v</!uG&!/Hj1!$3M2!tW+n!tW%:O3SA;Q!%Gq7!/Hp5SA<O2SA=O2SA>!$3h/A=!$3h$51f@Q!$3Z$l!$3Z,A;QA<!$3Z751!$3ZVn!$3ZCn!#PH'n!#PH'n!#PH'n!$3Z'Q!$3L%A:!%Gn+A:O2O6QA;!zj'8!x6$c!%Gk050!%Gk5A8!|<&!s\$A8!$3h3!$3>$SA?O!$3A~!$3A~!$3ACq2L!v3%q!{o%!$28,S!$2j$!#z7&!$/`-<1O3SA@!$/-Z?TQ?UQ!$,%8?XQ?ZQ!$'&lQ<EQ!&b#eaO1fKp+02Ip+02Qp!0/h&]p+04^!&b#{?_eQ!$$H2<1Q!$#^1<0Q!$#%-!&]V+!$'f$?eQ?c!#~v4!&]U$!#~kDA@O3O4SAAeQAA!#~k%!#~[';~Q?iO3SAB!#~M5ABO4SACeQACQ!#qu-@IQ!#mH-!#j3-!#fp8!#e:Z=0Q!&<e3aO!&<ed!x|B!&<em!#c+&!#by%!#Yo$!#S\B=RO3SAD!#S\Q=T!#STGAEQAB!#ST7!s@$O4SAF!#ST:!tb%!#S8/AF!#S8MAEO1SAG!#S8>AG!#S8+AH!#S8CAE!#S8D!tD%I!#S85!s@%JO!#S8K!u20AH!#S8C!tm-!#S88!te,!#S8&!t]:!#S8CPp!#S8I!u:3!#S8B!u:/!#S87!u:-!#S8%!u:4!xt'cQAG!#S8,AHQ!#S&B!xO/!#S&7!xG-!#S&%!tL2!#S&C!vX$!#S&@AG!#S&,AHQ!#RtB!vR/!#Rt7!vR-!#Rt%!u+4!t:+!#R]A!v@/!#R]7!v@-!#R]%!t:0!#R]C!v>$!#R]=AHQ!#ROB!v-/!#RO7!v--!#RO%!tr2!#RO2!sx/!#RO7!ul-!#RO%!sx-!#ROC!uj$!#RO'!#Qh?!tX/!#Qh7!tX,!#Qh&!tX0!x$%!#Q3-!%pk$!#Q`+K!#Q`G!%r#%!#QK?!t$%!#QK7KQ=mQ!%p]-!#OU$!%ot-!#O;0!vA$!#O;=!#Ny0P!#Ny/!#MzF!t-$!#Mz'A>f0Q!#I@~!#I@~!#I@D!sp$qf!%hO>!sO$!%hI%!sU$p!sU$1!sT$12!sT&12\1112N!sN'21!%gT%FQ20O2!%jv+i2r3Fn!%i5$r!spL!$V#?!0{w%4!0{w84!0{w$4!0{wI4!0{w>4!0{wCei2s4C18!vU%si2t3Ww!']~$ti2u3P!$&D%ui2v3P2!&]2$v!x_Ci2w3P2!'1h$w!xf7!sS1x3P2!'2K$x!sSEy3P2!#O2$y!tUEz3P2!ub%z!sSE{3P2!+G?${!sSE|3P2!s3%|!sSE}3P1!&a,$}!sSE~3P1!$QW$~!sSD302P!t#$30!vXD312P!v&$31!sRE22P!tR$32!sR?!|/$332UWpB2133i343UPV!s3$4i353UHD!s3$5i362UI!s2$6i374UPV2!s4$7i384UHD!s4%8i392UO!s2$9i3:4UPB1!s4$:i3;4UST8!s4$;i3<4UST!sB%<i3=3US!s3%=i3>3US!sN%>i3?3MZm!s3$?i3@1!}X$3@i3A3MH!s>%A!s9'B3MP!s9%B!s9'C3MW!s9%C!s9'D3_H!w:%Di3E3HGR!s3$Ei3F3_H!vT%F!w$EG3_H!|j$3G!sSEH3_H!}2$3H!sSEI3_H!}2$3I!sSC!sF+0!ss;J3_H!}R$3J!sSEK3_H!}R$3K!sSEL3_H!zN%L!sSEM3_H!}R$3M!uwEN3_H!s3$3N!sSEO2_H!sR$O!{PEP3Hfl!xv$Pi3Q4RODP!s4$Qi3R4RODS!s4$R!s:%!s2%i3S3HIN!t0$Si3T4HOUT!s4$T!ulEU5Hstrm!sU$U!uAEV3HPB!sS$V!sSEW3HHD!sS$W!sSEX3HPV!sS$X!sSEY2HW!sR$Y!sREZ2HS!sR$Z!sRE[3Hsp!sS$[!sS=i3\2RF!wB$\i3]2Ch!s2$]i3^2Cp!s2$^i3_2Cw!s2$_i3`3Hol!s}$`i3a3Hao!s3$a!weEb4Eout!sT$b!sTEc3Ein!sS$c!ubEd2Lh!sR$d!sREe2L!v5%e!sREf2Lw!sR$f!{TEg4HGO!#6-$gi3h3HR!s3%hi3i2HC!sm$i!s+$Ki3j2MF!s2$j!tSC!sL$L!sLH!~JFk3HR!tY%k!sSC!wiC!sl$N!sLHO!x]El2Zs!sR$l!sxH]!v/H^!sLH_!xJC!v{%i3m2MP!s2$m!w/En2M!}`%n!tRH!#6xEo3Hpb!sS$o!syHO!syEp3Har!sS$p!sSEq3Hsc!sS$q!sS'1!{s<r4El!,~S$3ri3s3Eh!s3%s!xxEt3Ew!sS%t!sS=i3u3HS!#<'$ui3v3HRZ!s3$v!t/Ew2H!#8E$!#H:'10!u>;x3Hlk!sS$xi3y3HRG!s3$yi3z3HDI!s3$zi3{1X!s1${!t2$Mi3|2m!#<n$|i3}4reg!uH%}o").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x60c: need_more: a0 := 0, to the epilogue (+0x750)               *)
(* ------------------------------------------------------------------ *)

Lemma ret0_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x5f0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) m s6u_rom)
    /\ getr R 10 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 3%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds.
  ex1. split; [exact Hms|]. repeat split; reg1 HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xa8: INSERT_STRING(s, strstart, hash_head), to +0x170 (a1 = hash_head, a0 = strstart) *)
(* ------------------------------------------------------------------ *)

Lemma ins_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> ds_strstart X + 3 <= 2 * ws ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0xa8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x170)) : word) M s6u_rom)
    /\ DI m1 M (ins_str X str)
    /\ HREGS R /\ getr R 11 = zw hh /\ getr R 10 = zw str
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hs0 Hs3 Hih Hhm Hwm Hsh Hwb Hhb str h hh.
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_window _ _ _ _ Hsc) as C96.
  pose proof (ds6u_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6u_ins_h _ _ _ _ Hsc) as C128.
  pose proof (ds6u_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6u_w_mask _ _ _ _ Hsc) as C88.
  pose proof (ds6u_head _ _ _ _ Hsc) as C120. pose proof (ds6u_prev _ _ _ _ Hsc) as C112.
  rewrite Hhm in C140. rewrite Hwm in C88.
  set (hx := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1)).
  assert (Ehx : hx = h).
  { subst hx h. rewrite (wb_get (ds_window X) ltac:(intros j Hj; apply Hwb; rewrite <- Lw; exact Hj)) by (rewrite Lw; lia).
    rewrite <- Hhm. apply update_hash_sllw; try reflexivity; lia. }
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1) ltac:(lia)) as Rhx.
  fold hx in Rhx.
  set (Y := Z.land (ws - 1) str).
  assert (RY : 0 <= Y <= ws - 1) by (subst Y; rewrite Z.land_comm; apply land_mask_range; lia).
  assert (Rhh : 0 <= hh < 65536) by (subst hh; apply Hhb; rewrite <- Ehx; lia).
  assert (Epb : pb (ds_head X) hx = hh) by (subst hh; rewrite <- Ehx; apply pb_get; [intros j Hj; apply Hhb; rewrite <- Lh; exact Hj | rewrite Lh; lia]).
  apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14.
  run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; false; false]
    [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 38); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40);
     RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)]
    NoPins
    [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 2 ^ 63); (41%nat, 65536); (42%nat, 2 ^ 63); (43%nat, 65536)]
    [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; HD; ws - 1; PV; pb (ds_head X) hx] X.
  5: ob_sok_pre. 12: ob_sok_one. 11: ob_sok_one. 10: ob_sok_one. 9: ob_sok_one. 8: ob_sok_one. 7: ob_sok_one.
  6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one.
  3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: ob_sc_one.
  19: ob_sc_one. 18: ob_sc_one. 17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one.
  12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one.
  4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
  clear_aparts. rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms. norm_sx Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
    [KInsH; KPrev Y (arr_get (ds_head X) hx); KHead hx (wrap16 str)].
  ex2. split; [exact Hms|].
  split.
  { eq_DI. change (ins_str X str) with
      (set_head (set_prev (set_ins_h X h) (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh)) (arr_set (ds_head X) h (wrap16 str))).
    subst hh. rewrite <- Ehx. st_close ltac:(first [subst hx; reflexivity | rewrite Hwm; apply Z.land_comm]). }
  split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x170: hash_head != NIL && strstart - hash_head <= MAX_DIST ? (longest_match, ret +0x478) : +0x184 *)
(* ------------------------------------------------------------------ *)

Definition hck_pc (X : deflate_state) (hh : Z) : word :=
  if fl_cond X hh then ((waddr! AddrU.f_longest_match) : word) else ((waddr! (AddrU.f_deflate_fast + 0x184)) : word).

Lemma hck_blk : forall regs m1 m X hh,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw hh -> getr regs 10 = zw (ds_strstart X) -> 0 <= hh < 65536 ->
  0 <= ds_strstart X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x170)) : word) m s6u_rom) (mkst R (hck_pc X hh) m s6u_rom)
    /\ HREGS R
    /\ (fl_cond X hh = true -> getr R 10 = zw S /\ getr R 11 = zw hh /\ getr R 1 = ((waddr! (AddrU.f_deflate_fast + 0x45c)) : word))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X hh HDI HRG Q11 Q10 Rhh Hstr.
  open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_w_size _ _ _ _ Hsc) as C80. rewrite Ews in C80.
  unfold hck_pc, fl_cond. rewrite Ews.
  Local Ltac hck_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [let HX := fresh "HX" in intros HX; first [exfalso; discriminate HX | split; [reg1 HR Hfr | split; reg1 HR Hfr]]|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec hh 0) as [Hz|Hnz]; cbn [negb andb].
  - subst hh.
    run_open 3%nat [true] NoReads [(11, ELit 0); (10, EVar 35%nat)] [(35%nat, 65537)] [ds_strstart X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    hck_fin HRG Hms HR Hfr.
  - assert (Hc1 : szwrap 32 (ws + -262) mod 2 ^ 64 = ws - 262) by (rewrite (szwrap_small 32) by lia; rewrite Z.mod_small by lia; lia).
    assert (Hc2 : szwrap 32 (ds_strstart X - hh) mod 2 ^ 64 <= ws - 262 <-> wrap32 (ds_strstart X - hh) <= ws - 262)
      by (apply szwrap32_u64_le; lia).
    destruct (Z.leb_spec (wrap32 (ds_strstart X - hh)) (ws - 262)) as [Hnear|Hfar].
    + run_open 10%nat [false; true] [RVal (EVar 37)] [(11, EVar 36%nat); (10, EVar 35%nat)]
        [(35%nat, 65537); (36%nat, 65536); (37%nat, 65537)] [ds_strstart X; hh; ws] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      hck_fin HRG Hms HR Hfr.
    + run_open 10%nat [false; false] [RVal (EVar 37)] [(11, EVar 36%nat); (10, EVar 35%nat)]
        [(35%nat, 65537); (36%nat, 65536); (37%nat, 65537)] [ds_strstart X; hh; ws] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      hck_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x184: match_length >= MIN_MATCH ? +0x18c (the match) : +0x480 (the literal) *)
(* ------------------------------------------------------------------ *)

Definition mlk_pc (X : deflate_state) : word :=
  if 3 <=? ds_match_length X then ((waddr! (AddrU.f_deflate_fast + 0x18c)) : word) else ((waddr! (AddrU.f_deflate_fast + 0x464)) : word).

Lemma mlk_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_match_length X <= 258 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x184)) : word) m s6u_rom) (mkst R (mlk_pc X) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hml. open_di HDI. open_hregs HRG.
  pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  unfold mlk_pc. destruct (Z.leb_spec 3 (ds_match_length X)) as [M3|M3].
  - run_open 4%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 259)] [ds_match_length X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open 4%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 259)] [ds_match_length X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x478: back from longest_match: match_length := a0, then the +0x184 test *)
(* ------------------------------------------------------------------ *)

Lemma lmret_blk : forall regs m1 m X ml,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw ml -> 0 <= ml <= 258 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x45c)) : word) m s6u_rom) (mkst R (mlk_pc (set_match_length X ml)) M s6u_rom)
    /\ DI m1 M (set_match_length X ml)
    /\ HREGS R /\ getr R 10 = zw ml
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ml HDI HRG Q10 Hml. open_di HDI. open_hregs HRG.
  unfold mlk_pc. cbn [ds_match_length set_match_length].
  Local Ltac lmret_fin HDI Hms HRG HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [the_DI|];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.leb_spec 3 ml) as [M3|M3].
  - run_open 4%nat [true] NoReads [(10, EVar 35%nat)] [(35%nat, 259)] [ml] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. lmret_fin HDI Hms HRG HR Hfr.
  - run_open 4%nat [false] NoReads [(10, EVar 35%nat)] [(35%nat, 259)] [ml] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. lmret_fin HDI Hms HRG HR Hfr.
Qed.

End Walk.
End FXG.
