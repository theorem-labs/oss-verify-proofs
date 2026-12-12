                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): its line-leading runs leave symex's five side-condition asserts open, each closed in its own sentence (last goal first) by symex's own tactic and run_gen's tail, the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); statements unchanged. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6u_1 () := KReplay.lz_vm "#$upC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U9DeflKit6u2DI!so_!tp$BlkApi6u=DSLOW_FRAME6u!s}l:!s}'6uC<!szbSlow6u_13FXG4Walk5HREGS!x<25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!zs>Z01C!xor<ds_lookahead!te<3mul!tf@2!tfs9ds_w_sizeC9!t$T2E17BitsLib2BR!yJ_6Segs6u8s6u_segs!|-jFd!vNs>ds_lit_buf!vS$!tviRZ!xFxindow!t$s7ds_prev!s~w!|'$!s~vstrm!#3,72eq!#8]-!}$60!~hwhash!}'$!tc:x00I8!tET6CatSim6msteps00C!siU8PropExec4mkstK!#<9C!#=N,!u7-4True!#6BW!~o37s6u_rom!#92t8fillr_pc!vD`getr!#67X:SymEx2Expr2zw!#?x;4bool00!t2Y9!t2%Tac6reg_inK!t5<list!#B?-!sF81K!tuA2!#9:`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!~df9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufC!#DS7notK!#J&B2!v2`5cell!xUc8p!#=b%!t{<3na!}u?!sE$!#FRf6ZIface7arr_len!sxrge!~[c6p!#@&$!sldhea!{/[Z!#47&z!#47k6p_strm!t_b9zsl_input!#OElzsl_outA!#PA`!#G1+6RZmisc!ssi3CST!ual5rod!u\k3GDo!#Ok<sub!#4]75proj!#B4_:TreesRod6uAtrees_rod_clear!#UJm;got6u!s}%!u?=2!#3Cl3arr!#Hur8cs!|:&!wn<ad!#Tx<6of_natC!#9T;length!u+s:cs_out_!#N^u<cs_avai!~N$!xE86eq_ind!|1i<region_facts!wJ=pow!#['=t!#60a6zp!#Eh]!sl'5zp_in!skZ!}h'@!#B;$!}g$apart!~fj3R!~Xa!sq-9trod_ok6u!wY34Znat5Nat2Z9is_nonneg!w~<>pow_po!sN'I!#Pq<!#`o<:pow!sf&!#QY72eq01!#N4;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vu$!#hI=!#Mx$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#SR=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#TrA1!sxA=!sx0C!zN<4find!vDE!vgF7!#^b8or!#XdZ!#6Q'5tr_lo!skfhi!skb8tr_sdesc!snV3D6S@!#]y'_1_free6wf_lbs!#3T?3!sD@!|;F5!t|e2!t|$4hide!ssk6hidd!#QQW!#?l59dsh_flush!svi8!#=\%i!|H6;ZifyClasses;rew_iff_rev!#BJ2Peano2lt!siB5mkrelI!#Ui?0!#=?=6inj_lt!#5gH5!#Fg;3fs!#D\,5Lists7ListDef3nth!#9=<prod!~BX!y,+!#KW%!y,$3ZRFK!t:A1!u;=sndC!#j'?;bv_unsigned!#M_k6zrh_S8!#K'<modulo!t>r1!svl9zrh_strm!syv8!syl7zrh_PB!trm5zrh_O!tnqHD2!ugrV2!ugqI!zEqHD!svqPV!ueqW!}L<4lxor!$'L?3!#=}nwsz!uP_4DS6u>ds6u!$,v,!#@\W!#ih%4cell!v;<8eqb_spec!#8F;7reflect!#N7=3eqb!#7R;4andb!sa=lt!sC=8lt!tkB8BoolSpec00K!#:s96Forall02I!vdY!#wZ$8sidecond!#FdZ!sn+c_deno!#WjY!#y8+3mkE!#;f<app!t/c6NoVa!#p9W!|%83dfF!{~V!#^A??ds_dyn_ltree_fc!t-{d!t-'!wzcF0'K!zDi5!snY!$$t,4e!#Ru$!t^i1K!$E6?5Instr;branch_!sX$2!u8j!tHU5!#6N_<cell_read_a!#eN88!#eN$_!#T=69SatDivModCZ_mod!#^R%!#^Y'!#ISF1!#6/;9mod_small!#KSA9and_morph!sOB6eq_if!#}E88!#M#$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#M}Dapp!$2c^3rd!#gCY!$2b-ed!$$XC1!$NR:?!s<26BvBase=bytes_le_to_Z!#;6B1!#:F_9scs!#:Gh=!t^%_of_rev!#f{73and01!~nj3!snj8!uoc7pins_okI!t^i0!#[GD4!zuevv!umc8vb_goal!$6af;LmatchModel8wb_range!s~sp!s~'!v[c3vf1!v\df!v\'!z<crg!so$!#Ft_6!#xC$00K!slg!#4@`7flat_ok!sk`6sok!sj\!wl-!v{&!wld;symex!#lw$C;!srT!#Rn0!$G:/dsCu!w|`9sym!$]u%1!y[asentry00I!t]j!#N@`3run!w}d!uH$!t]%!$P|=N00!#c+@5bv_eq!{}aregs!{}e_reg!#3zdchang!$D`Z!sn-sr_pi!$GtZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#Bi^!v-+_log!zNA4BvWf!$&~9x01!$Tdt9HREGS_via!#M`;tra!xxb6s!$Ea]!zT,:!$Sz$_!$=e:6eq_sym!$,u<eqb_neq!$#OE!#|R85Fals!$03>6ltb_ge!#RoS!#yR6!$/X:2!#QZC5Psatz06!sOK5!sOK7!sOK2!uFN1".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6u_1 ()) [] "#3_?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Dg007nS1Ef2f1f0O<g009BS1Ff4O1g00:ZS1Gg00;5S1Hg00;QS1Ig00;oS1Jf2O1O2Q1HQ!s2%g00=LS1Kg00=iS1L!uf/Mg00>GS1N!tQ$O1O2S1OO2O2f2Q!u#HQ1DQ1Ef5f4f3O<Q!td$?aS1Pg00@bS1QQ!t?&!s%+1!wE71!s/11!to+RO1S1SO1S1TO1!s$,S1UO1S1V!s:/O1S1W!t=71Q!sO5X!tf:1Q1U!sR1O1S1Yg00An!uy=O6S1Z!vF1Q!w7$C7S1[!vz&!t@$!yw$\O2S1]f5f4O;!vQ%DVS1^!w5M6f5g00E_S1_!y$&G9S1`!s2&HQS1a!s2&IiS1bf4O1O?!t8%KAS1cg00K[S1dQ1Nf4O1Q!xn,3Q1GQ1cQ1dg00L9S1e!sG%e!sG-cQ1dQ1[!s?%!uT'O3O2O2O2g00MVS1fQ1>!s%$Gg00N0S1gQ1Qg00O3S1hp,2fxf9g00P4S1iQ1<!wT1!y9>1Q!}P%j!wc,k!s,%l!w{3mg00PWS1nO3S1of7g00Q3S1pO5Q!tQ'0g00R>S1qf6O1f7Q1pO5!uy&Ff0O1!v''=g00SYS1rf0Q1iQ15!t~'4O1S1!xJ$!t4$tO2S1ug00TZS1vQ1Jf6!t\$3Q16Q15O1S1wQ!wE$U^S1xg00V>S1y!tV$WES1zQ1wQ1tQ!s/&!t8+1!t8&{!t8&g00WeS1|Q1wO1S1}O3O3S1~!wD$XES20O3S21!u1%Q1rf2f1O2S22Q1rf;f1O2O3!#4T$i201rpB1120!x,%i211RpB0121O2f0Q1PQ1QQ1WQ1XQ1YQ!{L5]f7f6!{,$Q!{$O9f8Q1_f7O1Q1`!s,%a!s,%bf7!zl&!z$'N!s?%!zb6Q1e!sB%!z]77!z]7!tvS:f9Q1_f8!tv%!s,$a!s,%bf8!tv48!tv>8!tv;8!tv5Q!|N-Q!|I$!zq+=Q1of;Q!{,1Q1qf:O1!s>&!{$8Q1uQ!zQ%:!zQ'wQ!y:+!y1%?!y1/!y+/!y#/!v[N<f;Q1_f:!v[%!s,$a!s,%b!tT$!v[1;!v[>;!v[;;!v[7!s{-<!s{><!s{;<!s{3!wV>AQ1of?!wV6>O1!s>&!wVB>!wV<C!wVG!u`'>!u`>?!u`;?!u`5!s]-@!s];@!s]1!v=>EQ1ofC!v=6BO1!s>&!v=BB!v=<G!v=MefB!uB;C!uB1g00Xe!#5JCEfDf=!#@~&YjS23!sY/fE!sR'fDO8!sK%[5S24Q1Q!sB%fDO4!s>%\?S25fD!uq$g00]VS26!sM'p!sM,^_S27!tY+fE!vS$g00_fS28!sz%g00`jS29!vn%28fEg00b2S2:p,1pO1Q1]O3!#:j$c?S2;!uy$A!sw&0O1g00cXS2<Q1@O1S2=O3O1S2>Q!sP'!w6$1Q!s?%!#95&21x!w@$!w>$!s$,!tP$!v21F!v2+E!v2$Q!v,%!s=$fE!u^$Q25fE!xs%!u{%F!sV&!sC%!uv-F!u[+!sf$Q!ul-FQ!ug3Q!u;/H!u;4!u65!{6>JQ1ofH!{66GO1!s>&!{6BG!{6<L!{6F!vs2H!vs+G!vs/I!vs$H!vs+H!vs/I!sV$H!vs5I!vb+I!vs3I!vsAK!vsH!tl'J!tl$I!tl+I!tl/J!tl$I!tl5J!t[+J!tl3J!tlAL!tlD!x_>NQ1ofL!x_6KO1!s>&!x_BK!x_<P!x_G!vQ$L!vQ$K!vQ+L!vQ/M!vQ$L!vQ5M!v@+M!vQ3M!vQAO!vQF!tW$M!tW/N!tW$M!tW5N!tF+N!tW3N!tWAP!tWB!x$>RQ1ofP!x$6OO1!s>&!x$BO!x$<T!x$G5fO!v</Q!v<$P!v<5Q!v'+Q!v<3Q!v<AS!v<D!tK'R!tK$Q!tK5R!t:+R!tK3R!tKAT!tK@!w_>VQ1ofT!w_6SO1!s>&!w_BS!w_<X!w_G!v0$T!v0$S!v05U!uw+U!v03U!v0AW!v0B!t61V!s}+V!t63V!t6AX!t6>!w>>ZQ1ofX!w>6WO1!s>&!w>BW!w><\!w>G!us-X!ub+Y!us3Y!usA[!us@!sh$Z!sy3Z!syA\!sy<!vl>^Q1of\!vl6[O1!s>&!vlB[!vl<`!vlG8f\!u^3]!u^A_!u^>!sf$^!sfA`!sf:!vD>bQ1of`!vD6_O1!s>&!vDB_!vD<d!vDI`!uKAc!uK:fV!#RJOcfbQ1_faO1Q1`!s,%a!s,%bfa!#_e+d:S2?Q1Qfcg00e=S2@!ti'LQ13O1g00fES2Ag00fdS2B!s8$gCS2CQ1dQ1_fbO1O2g00hUS2D!s:/O7!x3$!t'+igS2E!t''MQ2A!s%$BO1O1S2FQ!sw&`!sc%Q!sr&`!sr9jmS2G!sr-!se+a!se1a!se-g00l3S2H!sj'm>S2I!sj%!v`&1SQ1b!sX$6!sV%nDS2J!sV$!sH$!sD'!#Lq%oMS2K!sA23!sA$10aS2L!wrMdfc!sg'<g011nS2M!sK$!vk&!u~&!uF&!sQ'5O!#<F'!~w@gQ1ofe!{Y6dO1!s>&!{YBd!{Y<i!{YG!w}$eQ!yq3!xn'!x&'_!t6$!x&+!s5&!xi/fQ!yX0!yK-e!yK1e!s`6!yF:!s`0a!s`0H!s`&!y<7e!y<&Q!y7%f!xt+e!y7&Q2K!s<2!#5k$!y,Ngff!sb'<Q!y$-e!y$%!s,$!u$$!sL'!y$2!us'g!vU<f!vU1f!vU3g!vU<!s`0a!s`0H!s`&!vU7f!vU1g!v?+f!vU-!s<1!vUThfg!sb'!vU0f!vU%!s,$!u$$!sL'5!|UHkQ1ofi!|U6hO1!s>&!|UBh!|U<m!|ULi!x:<h!x:1h!x:3j!x:<i!x:1i!x:3j!x:9i!x:1j!w|+i!x:-!s<1!x:Tkfj!sb'!x:0i!x:%!s,$!u$$!sL'5!{g7k!uq<j!uq1j!uq3k!uq9j!uq1k!u[+j!uq-!s<1!uqTlfk!sb'!uq0j!uq%!s,$!u$$!sL'5!{'FoQ1ofm!{'6lO1!s>&!{'Bl!{'<q!{'Lm!wV<l!wV1l!wV3n!wV9m!wV1n!w@+m!wV-!s<1!wVTofn!sb'!wV0m!wV%!s,$a!s,%!sL%5!zG0!u5$o!u59n!u51o!tw+n!u5-!s<1!u5Tpfo!sb'!u50n!u5%!s,$a!s,%!sL%5!ycDsQ1ofq!yc6pO1!s>&!ycBp!yc<u!ycG!vr$q!vr9p!vr1r!v\+q!vr-!s<1!vrTsfr!sb'!vr0q!vr%!s,$a!s,%!sL%5!y#-!te$s!tO+r!te-!s<1!teTtfs!sb'!te0r!te%!s,$a!s,%!sL%5!xWBwQ1ofu!xW6tO1!s>&!xWBt!xW<y!xWG!vJ$u!v4+t!vJ-v!s<+u!vJWwfv!sb'!vJ0u!vJ%!s,$a!s,%!sL%5!x/+Kfw!tJ+v!tJW!vw$!sb%!tJ0v!tJ%!s,$a!s,%!sL%5!wl@{Q1ofy!wl6xO1!s>&!wlBx!wl<}!wlGKfy!v/+x!v/W{fzQ1bfy!v/3y!v/%!s,$a!s,%!sL%5!wQ&!t2N|f{Q1bfz!t23z!t2%!s,$a!s,%!sL%5!w9=p+01@Q1of}!w<6|O1!s>&!w<B|!w<;p+01B!w?G!uuN~f}Q1b!tB$!#x|$138S2Nf~!ti$!sn%!s3&Q27g014GS2O!sz@Q1bf}O1O8!v,$f~!xf&8f~g015QS2P!sS'O2S2QQ1DO!#XC2p+01A!#c3@!wq-!tm$`!s,%a!s,%bf~!wqEDQ1o!vr$!wt5!tO$O1!sD,!wzA!sU&!w}=F!w}C!s@%f0Q2N!ss&!wE+!tS$!wH'Q!wCE!t['!wF$C!sd%!wI&!uF%!w:=D!#gGB!t`,C!t`RB!t`'D!sd%!t`-C!t`>E!#d|>!xr,!t`+`!s0+a!s0+b!s0&!x~CH!x~&F!x~9E!x~%F!x~JE!x~?J!x~K!w7,E!w7RE!w7'G!u+$!w7/F!w7>H!#i5B!tNKF!tN'H!tS$!tN/G!tN>I!#g&<!x]1G!x]+G!x]+G!x]+G!x]EL!x]&J!x]9I!x]%J!x]JI!x]?N!~]M!v}KH!v}'!tL&!v}-J!v}>L!#k%Ap+01K!sf>M!#k%:!wc1K!wc+K!wc+K!wc+K!wcEP!wc&N!wc9M!wc%N!wcJM!wc?R!wcM!v=$M!v=>P!v=IN!v=+N!v=+N!v=+NO1O5g015ng016IS2R!t%$O1g017bS2S!s5&f>O3Q!sC/97!s5&QO1Q!sM%QO1f?O3!s4-!tZ3Q!tZ+Q!tZ+Q!tZ+Q!wq%!vs%d!#eq'p+01RO1O2Q1O!wE&!sF/`!sF-!$=I6!#U6&!sM-e!sM2g019RS2Tg01:`S2U!t^&RO!w#$!s5$!sW&1S2V!t'-g01<9S2Wg01<VS2Xg01=6S2Y!sA%=VS2Z!sr/O2O1S2[g01?1S2\!sA/S2]O2Q2WQ2XQ!sf$Q!sa%!tF'O2S2^O1S2_Q!s_%!s?/`!ta&HQ1IQ!so$1HQ2_Q2[!ys%!#<A&!{k?W!{k&U!{k9T!{k%U!{kJT!{k?Y!#E-E!xq5T!xqBU!xqIU!xq9Q2TQ!xg+U!xg%!xX/!wa6!sO'!xD%aQ!x?+!s<$S2bO2Q!wa2b!wa,a!wa1!uH7V!uHIV!uHFV!uHKV!uH,c!uH,!s<$S2d!uH5d!uH,c!z%K[!z%&Y!z%9X!z%%Y!z%JX!z%?]!z%S`!sy'!w?FY!w?FY!w?KY!w?,e!w?,!s<$S2f!w?5f!w?,e!y_>!tw$Z!twFZ!twKZ!tw,g!tw,!s<$S2h!tw5h!tw,g!y6I_!y6&]!y69\!y6%]!y6J\!y6?a!y6Sa!sy'!vnC]!vnK]!vn,i!vn,!s<$S2j!vn5j!vn,i!xe2!tN/^!tNK^!tN,k!tN,!s<$S2l!tN5l!tN,k!x<Gc!x<&a!x<9`!x<%a!x<J`!x<?e!x<I!vE/`!vEKa!vE,m!vE,!s<$S2n!vE5n!vE,m!}R4!t/7b!t/,o!t/,!s<$S2p!t/5p!t/,o!wLEg!wL&e!wL9d!wL%e!wLJd!wL?i!|bM!u~7d!u~'!u{,!s9&!ux3!sE'e!sE&!v+&!sx4!sF&!s&$2!sf6f!sfBf!sf,!w'Ak!w'&i!w'9h!w'%i!w'Jh!w'?!#}LF!u]2h!u]Bi!u],g01@NS2q!#5O,_p+01!#zQ$1d!#vJ$p+01l!$0%;f0!$/t'!v:$!t&$7i231z!tr$3ftQ1OfEO6!st,k!$0w<1O!su0!#{t&!tr0`!t7+!tr0m!$$F1!th,!sW$!#x7%!tc&q!#>6+fB!tj/l!$%42!sN+!st0k!tg7a!t6+!tg0n!#z&1!tg,!sW$m!tg0n!#9g+f?!tg/!#zp3!sN+!st0!u]&g01@j!#f2B5flushp,2ra!#Ud,p,2HHO<!zl$!|S%D!sD$!yj$!s0$g01B=S2rQ1M!$pz&!s%/!$y~$2!#M_%tO1S2uO1S2vO2S2wO2S2xO2S2y!t0-Ip,1SO2S2z!zv$W!#va$!$ye:!s+%{O1S2!s'$!#iU$!s$-S2}O2S2~Q!t=$30O2S3!}5%Gg01BZS32!|B$!zD&O2S33!tG%!zX-OO2S34!si$O2S35!t}/!y;+O2S36!sa'E!sa07!tL&8O2S39!sd1G!sd,:!sd'!xL+K!vv$!#?]'!tL$;!ss&<O2S3=!ss1:!ss,>!ss'!$CE,2S3?!sd&@O2S3A!sd1I!sd,B!sd'I!}T-!wH-2sO1S3C!w-+2S3D!t$&EO2S3F!t$/g01C6S3G!z/$O!#4@&WQ!s8+Q2`O2!v}+H!s_/D<S3I!s_,32!s_$!s8'!|}&2VO2S3J!sj-KO2S3LO2S3MO2S3NO2S3!wQ$PO2S3QO2S3R!#8i$2yQ3R!#84?23!#84$21!#84720O1!sD,!#84C20!#84=25!#q8F!u$%GQ31Q3Q!u1A7!u1&5!u194!u1%5!u1J4!u1?9!u1F!u$&GQ35Q3P!u1A;!u1&9!u198!u1%9!u1J8!u1?=!u1G!u$%GQ39Q3O!u1A?!u1&=!u19<!u1%=!u1J<!u1?A!u1G!u$%GQ3=Q3N!u1AC!u1&A!u19@!u1%A!u1J@!u1?E!u1G!u$%GQ3AQ3M!u1AG!u1&E!u19D!u1%E!u1JD!u1?I!u1G!u$%GQ3FQ3L!u1AK!u1&I!u19H!u1%I!u1JH!u1?M!u1G!u$%GQ3HQ3K!u1AO!u1&M!u19L!u1%M!u1JL!u1?Q!u1GHQ3Kg01EAS3Sg01FQS3T!#An$!#oa$Q2}g01G\S3Ufnp+01bg01HmS3V!#GE12N!#:x&WO1S3X!#;l&XQ3W!s>%YQ3VQ2^O1S3Z!sD'_O2S3[g01IRS3\Q1MQ2vO2S3]Q!#?O$1MO2S3^!sU'v!#:r$1IQ2w!#lz&S3_!s/'`!sN&!s\%ag01J:S3bg01JVS3c!t,%f1O3pB0000i242Ha!v+$4S3dQ3aQ3b!t9'!t-+!vX$4S3ef1g01K:S3fg01KTg01L:!t<'O2Q3^eS3gO1S3hQ3_p-0Q1dQ1|g01L[S3iO1g01MGS3jQ!s3'gS3kQ1df!v<$lg01NES3mQ1d!sE$NcS3ng01OGS3o!s;'P2S3pg01PQS3qQ3qg01Q1S3rg01QQS3sQ!sQ&Q3pQ!sG$Q!sB$R5S3t!sB;YS3u!#kW$SDS3v!u,$IO2S3wg01SgS3xg01TNS3y!sA$3O2S3zO4g01U1S3{O7S3|g01UQS3}!t27f3O6S3~O7S40Q2<Q3qO1Q3|O8g01V5!sX,rO2S41g01VWf0f2Q3fQ1xg01WIS42O2S4!%&#$!s9$if0f2O2Q42O3dg01XU!u,%f1O3O4S44i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!x{$8i294__p!s4%9S45!x<'!#BG%f0O!%:D$46!s7&!s3$7!yG-8!s+$9S48f0Q30p,1SfOO3i2:7__arith!tG$:i2;6__sat3!s6$;i2<!s6%2!s6$<!s<'=5cstr0!s5$=i2>4cstr!s4$>Q3XQ3YQ3ZQ3[Q3]Q3`Q3dQ3eQ!|_%1LQ1;O1S49O2S4:Q!|\+49!|\,rQ1M!s7$S4;!|g+4<!s/'=!|&&!|R%49!|R,!|L&4>!|L0!sk,!|L&4?Q3hQ4<f4Q!|2$4@!|2/!{x$Q!|$&Q3lQ!{l&Q3n!yg7Q!{N9Q3~Q!{L9Q!{G'Y4S4AQ1dQ3zQ!{P%2}O2O3S4BQ!{M$YWS4C!sG$!{n%MO2S4DQ10Q2uO1O3S4EO4Q3{O7O7S4F!{5,!tF>Q!t'$Q!s~%4DQ1<O3S4G!sn'8Q41Q44!zg%!z[%!zR%!zJ%!zB%!z?+f1!#J+$f0!u1$!#I8&4H!s=&1!s=%!wG2!zL&f0Q2z!zI$RO3!z>'?!z-%!tI%?!z-%!z:1@!sH%!tq%@!sN-=!z?%O:!#P,$Z:S4I!tV$~g01ZTS4JQ3!#tE$!s>$g01[YS4K!s;$!#Qn$!sT$}!#3v$4LO2!sQ'!si%\^S4M!si0Q2WQ!s9&!#RD3RO1S4NO1S4!$|:$1S4PO2S4Q!t9&!t-%O2Q3SQ!#;''P!#OX-Q3Ufop+01_Q!#:~4!s{%2S4RO1!#:{+4!#{y$!}36hQ3_Q45Q!~`%@!t6+f@!wB'!w25!vt/g01]f!#Vn%3HWF!#`%+!#[@%!%8W+!}}%!%Nz'!#V^+9O1S4SO2S4T!up%!uL4P!uL'U!uL0U!uL:4:Q4=Q4>Q4?!#3e%4SO2!#3Z,S!#3Z'4T!#3O+V!s/%!#3L0S!#3L2!#3I0T!#3I0Q3hQ4VQ4@Q4<f7!#3L%W!#3L,!#3O3g01_5S4X!~,$kQ1df2O2f!s=$SS4Y!}d$O4!#3rZ!#;184O6!~jB!#4,%g01`1S4Z!s4$!#<G$!%X8%2S4[!#4,&\O2S4\O3O3S4]Q3xQ!#4,,!#4&I!s]%!#3tJi2A4__x!#DQ$A!#4&0dQ1Gf2!#4,'1Kf1!tp$!#44'!#41'1Kf2!sA'!#487A!#4>'3>!zw/!|1'GO!tp%:i2B!#4'$7!s6$B!#4',!|G5!#4I%i2C!sZ%!uP%C!s`-!|i&i2D1H!s1$DO:Q1G!#3b%3?Q!#4`1Q!#4[%!#[q,!z]$]!#4`%^!#4`,3?Q!#4[24Q!s_/!sT%O2g01`TS4_!tG,2~!#4{&!#aD-!%V^7!sA%7O1S4`O1S4a!#\B'!s$4S4b!tX+!#aH;!#aQ0!su%S4c!sx;d!#6J/!u5-W!#7H-1WQ!#6y$e!#6y1S4ff!#j]$aaS4gQ4fO1Q!v$/3?Q!u+-4d!v^5!sO,!tB-4e!w/7S4hf!s6$gQ4h!~n$c0!#fXdHQ1I!sN'O2S4iQ1H!s6'!w-$4O1S4jO2S4kO2p+02H!$}sNp+02Up+02T!#l8$2SO!$7z%!s0%a!s0+b!s0&!%QQ$!#ie&2U!$w3D!t,$!vI$!#mI,!s8%!$ml,!ss&!$nQ8!si4`!si>!$g78!si4a!si3H!si,!$a=5!sT'!$a@+!sR$!sI$!sE-!$\;%!sB83!sB$L!wcPV!t`%!sk,<!$<s02T!ww+T!ww+T!ww+TO!$}tKp+02Y!#V-%W!#V-8V!#V-$W!#V-I!$4+$!#V-9[!#d{F!xD'W!y|IV!y|4V!y96X!y|?W!y|4W!si9!y|=W!y|4W!y|6X!y|<W!y|4X!y`/W!y|1!sB4!y|WY!t`%!sk,!y|3W!y|+W!y|+W!y|+WO!$~p:!t'$!w6?X!w64X!w66Y!w6?X!w64X!w66Y!w6<X!w64Y!vr/X!w61!sB4!w6WZ!t`%!sk,!w63X!w6+X!w6+X!w6+XO!%#QIp+02]!~2&[!~29Z!~2%[!~2JZ!~2?_!~2O[!y,?Z!y,4Z!y,6\!y,?[!y,4[!y,6\!y,<[!y,4\!xi/[!y,1!sB4!y,W]!t`%!sk,!y,3[!y,+[!y,+[!y,+[O!%$D8!t%$!vI?\!vI4\!vI6]!vI<\!vI4]!v,/\!vI1!sB4!vIW^!t`%!sk,!vI3\!vI+\!vI+\!vI+\O!%$tGp+02a!|N&_!|N9^!|N%_!|NJ^!|N?c!|NO_!x@?^!x@4^!x@6`!x@<_!x@4`!w|/_!x@1!sB4!x@W!tt$`!sk-!x@3_!x@+_!x@+_!x@+_O!%%^6!t#$!u\<`!u\4a!u@/`!u\1!sB4!u\W!sc$a!sk-!u\3`!u\+`!u\+`!u\+`O!%&,Ep+02e!zt&c!zt9b!zt%c!ztJb!zt?g!ztG!wS'c!wS<b!wS4d!w7/c!wS1!sB4!wSWe!sp$!sk-!wS3c!wS+c!wS+c!wS+cO!%&f4!s}%!tj-d!u-1!sB4!u-Wf!sp$!sk-!u-3d!u-+d!u-+d!u-+dO!%'/Cp+02i!yY&g!yY9f!yY%g!yYJf!yY?k!yYG!v}'g!va/f!v}1h!sB/g!v}Zi!sp$!sk-!v}3g!v}+g!v}+g!v}+gO!%'b/!sx%!te-h!teZj!sp$!sk-!te3h!te+h!te+h!te+hO!%'}Ap+02m!xb&k!xb9j!xb%k!xbJj!xb?o!xbG!v\$k!v\/j!v\Zmp+02l!sk&k!v\6k!v\+k!v\+k!v\+kO!%+RVp+02n!vv&!sm$l!tG6l!tG+l!tG+l!tG+l!$oXC31!w{&o!w{9n!w{%o!w{Jn!w{>33!w{G!v>P30!tk&b!tK'<!w'$N!sB$!ts$!su&!s6+!$uAK2o!$uA%31!sd%!yO%!s8$0!$qB<32!%+oJ!tb+`!s0+a!s0+b!s0&!x,C5!x,%33!x,832!x,$!sD&!x,D32!x,?7!x,C!s@%!%+{&32!wF23!wFQ!t[$!w4$4!sd%!wF-3!wF>5!%+{K34!t`R3!t`'5!sd%!t`-4!t`>6!%+{K!t`%`!s0+a!s0+b!s0&!x~C9!x~&7!x~96!x~%7!x~J6!x~?;!x~K!w7,6!w7R6!w7'!s'$7!w7/7!w7>9!%+{i37!tN'9!tS$!tN/8!tN>:!%+{I38!x]+8!x]+8!x]+8!x]E=!x]&;!x]9:!x]%;!x]J:!x]??!~]M!v}K9!v}';!tL%!v}-;!v}>=!%+{D3<!sf>>!%%dG3<!wc+<!wc+<!wc+<!wcEA!wc&?!wc9>!wc%?!wcJ>!wc?C!wcM!v=$>!v=>A!v=I?!v=+?!v=+?!v=+?O!%+{$d@S4l!#=iB!#tx=Q2Fg01eOS4mg01f:S4nQ2F!%q,&!s%/FO1S4oO1S4pO1S4qO1S4rO1S4sO1S4t!$'s%!$,C$8O1S4uO2S4vg01fRS4wg01g7S4xQ1dQ4nQ2XQ32g01gVS4yQ2FQ1MQ3fQ1!$6#&zQ4tQ4u!s:&!sr%{O<!$-543!$LX$2S4|O!$-5-|O1!$0[=!$8w2!$+2%!$+0+!$&#?Dg01h8S4}!$&{%!tm%~!$&7%!$&5:Q4vf!$<d$!$1eAO4O>Q28!x>%g01h_S5!$&V%g01i<S51g01iXS52!s<%O2S53!x8%j8Q1D!xr%2sp!xw1O6S54g01kDS55!s`%Q1IQ1IO4S56O4S57O3g01kdS58!sF&57O3!{+%1GQ1H!#rI'g01lAS59Q1<f0O2S5:!xo%5:Q34O2O2S5;f4f1!&`X%2S5<O2i2E2Hx!|A$E!s+$2Q1=Q5;!|,0!%EC1!sQ$!|,$!{Na4oQ4mQ4n!s/$!zl'L!$dZ,5=!x6%5>Q4wQ!zg1Q4yQ4oQ5=!zN&5=O2!z_&!zT:!&I5$2S5?!zT/5?!zT}!zI%5=O2S5@Q4}Q!zOE5>!zOVQ!zJ'Q51Q53!v6$4Q!yV%AO3Q!yQ,A!yQ2!#mh&!yB/7!yB%Bf6f1Q5<!#6O%!y4/B!y40F!y4zp!y4'p!y4,\!y#&C!y#:pQ1\!#4c&\O2S5D!y&AD!y&'E!y&0E!#4X}\!xwJC!xwgp!xw,F!xw0F!xw2G!xw6;!xw%Gf8!xw;G!xw0H!xwzr!xw'r!#3,/RO1S5H!y#&I!y#:rQ5H!#3$&H!#3$BF!x|'J!x|0J!#3$~!th'S5K!y/JI!y/gr!y/,L!y/0L!y/2I!y/6D!y/%Mf:!y/;M!y/0J!y/:g01lkQ1D!y-/!#;i3p,2HLO8!st$dg01n;S5!&I2$!xh%OQ1IO3g01n[!sqK32!$vY'g01ok!s^P!$ry,g021>!u6PQ5N!vq,!u6%P!u6&22Q!tVR:!tV-3b!scQ!$t/,g0251!u<U!#vK+O2S5Q!u<'6B!sqUE!sq0R!sq'7S!sqK4I!uM'!$uu,!t-%3J!su$!u]$8!vCL1HQ1M!$z-,g02:2!scRE!sc-;!v4L33p+03RQ1Fp+03W!#M1/rp+03X!&qD%4u!&rI$5SO2Q1v!{5$!#fi%!sU71M!sU&T!sU$Q!%fZ'!$Dj$;O1S5UO1S5VO2S5WO1S5X!st>LQ4`O1S5Y!s|&Z!tS&!$Ap%1!saAaO1S5[!sa&\!t_&!%$l8!$|S'|!#DA$!%>/$!s$&S5^O2O1S5_!t>@12Q1!%&U$5`!tC&a!tC:1Q!&}u+S5bO2S5cO1S5d!t/A1Q!wD$1S5e!t/&f!uL=1Q12Q!$HT0S5gO2S5hO1S5i!t9DsO1S5jO1S5k!t<&l!t<$g02<QS5mQ5cg02<oS5n!$Q+%O1S5o!vBC!x@%pO1S5q!s~&r!u<%5mQ5hQ!st0s!w8D{O1S5tO1S5!zh'v!st%1!%/B4!s%~!s%f2u!wr/!s$~!s$2S5wO1S5x!w1@2!w-$y!w%&z!w%0!z'%:O1S5{!sy'|O1S5}!yzC4N!sT%~!s~%60!xw&=O1S6!~<A1TO1S62!s_&3!t_,:O1S64O1S65O3!~z<OO1S66!sd&7!sd+2tO1S68O1S69!&|1&!s$3!#]2@Z!#]2%X!#]28W!#]2$X!#]2I!&W#;p+03!&W&F!uv/ZQ!#7lA[Q5TO2Q!#796[Q!#6{E[Q5\O2Q!#5~6[Q5aO2Q!#586[Q5fO2Q!#4@6[Q5lO2Q!#3[6[Q5rO2Q!#3$6[Q!~b$!{87[Q!zz$!zX7[Q!z=$!z57[Q!yw$!yg4[Q!yQ$!yA?!so1\!w#=\!w#G\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#=\!w#:\!w#A!}@A^!}@&\!}@9[!}@%\!}@J[!}@?`!}@R^!xv=_!xvG_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv=_!xv:_!xvC!sm1`!vbG`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb=`!vb:`!vb?!|XAb!|X&`!|X9_!|X%`!|XJ_!|X?d!|XRb!xYGc!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY=c!xY:c!xYA!sk1d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;:d!v;=!{lAf!{l&d!{l9c!{l%d!{lJc!{l?h!{lRf!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2=g!x2:g!x2?!si1h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv:h!uv;!{$Aj!{$&h!{$9g!{$%h!{$Jg!{$?l!{$Rj!wm=k!wm=k!wm=k!wm=k!wm=k!wm=k!wm=k!wm:k!wm=!sg1l!uY=l!uY=l!uY=l!uY=l!uY=l!uY=l!uY:l!uY9!zFAn!zF&l!zF9k!zF%l!zFJk!zF>40!zFRn!wP=o!wP=o!wP=o!wP=o!wP=o!wP=o!wP:o!wP;!se040!u<<40!u<<40!u<<40!u<<40!u<<40!u<940!u<7!yd@42!yd%40!yd9o!yd$!sD&!ydEo!yd?4!ydQ42!w3=3!w3=3!w3=3!w3=3!w3=3!w3:3!w39!sc14!tw=4!tw=4!tw=4!tw=4!tw:4!tw5!y&A6!y&&4!y&843!y&%4!y&I43!y&?8!y&R6!vn=7!vn=7!vn=7!vn=7!vn:7!vn7!sa18!tZ=8!tZ=8!tZ=8!tZ:8!tZ3!xHA:!xH&8!xH97!xH%8!xHJ7!xH?<!xHR:!vQ=;!vQ=;!vQ=;!vQ:;!vQ5!s_1<!t==<!t==<!t=:<!t=1!wfA>!wf&<!wf9;!wf%<!wfJ;!wf?@!wfR>!v4=?!v4=?!v4:?!v43!s]1@!sx=@!sx:@!sx/!w+AB!w+&@!w+9?!w+%@!w+J?!w+?D!w+RB!uo=C!uo:C!uo1!s[1D!s[:D!s[,!vJAF!vJ&D!vJ9C!vJ%D!vJJC!vJ?H!vJRF!uR:G!uR,g02=!$OE$!%T152Q12Q5UO1S6:O1S6!'m%02S6<!sP$!&/''!$%,76!|s%!s$&S6=O1S6>O2O2g02>\!t^$p!$;T&+04Fp+03nO5g02?l!$qt$4G!$$r65t!s{,?O2S6@Q4p!ve&F!$Q=$2@nS6A!%F9+I!tC$APS6B!v/$d!sA/3S6Cg02B3S6D!sY0S6EO2Q6EQ1xQ6BQ6C!y#A!%of%4!%of4xQ1=g02BPS6Fg02BnS6G!u#&L!v],1Q!#{-'6HO2S6If!~_$!'}/11!#{c&!s%/!#{u'j!w;/O1S6J!s51K!#z:%L!td%Q6D!tW/!uk$M!tA7!s+$!ss3N!ss&O!ss'!uL/5=!u3?!$$/'k!u#1!t#%P!t#&Q!sg4!uh/!+#Q26R!s]&Sn010!s#$20000!s401!s41!ww,!}ZE!%tA>4!%tAD1Q!y~$CKS6T!sx&KO1Q6H!z[$CmS6UQ32!s@2Q1HQ6H!s;,O2!w+,!sJ'S6VO3Q6I!zf$!sj-M!sj7M!$8m$!{/?S!{/&Q!v6$S6W!{23Q6Ff2Q42O2Q!y_5P!y_+XQ!y05P!y0&S6YQ6QQ!wqAS6Z!wt5Q!wtJP!wt?U!wt9S6[!ww0!vi+N!wo,DQS6\g02E2S6]g02F:S6^!#4^%Pg02G@S6_p+04Rg02HDS6`Q1dQ1zQ1d!#4y$zQ1dQ5W!s9'!#3w&!s=$!t<%OO1Q1|Q1dO1O3!s$%g02HaS6a!s0$IhS6b!$_}$!sR%a!s0&g02K4S6c!s5,LTS6d!s5&O4g02N4S6eO4S6fO3S6gg02O8g02P@S6h!$_M6!s%X4tO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6!sb$uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72Q6?Q4pQ!uG/!s@%3O1S74O1S75O1S76O4S77Q1zQ!x8$QHS78Q20g02RPS79Q6hQ!sT%:g02SBS7;Q1IO1O4S7<!s\%Q78Q42g02TJS7=Q76Q7;Q6HO1S7>O4S7?Q1|Q6]O1O3S7@O3S7Ag02U<S7B!yI'Q!#:^-!x<$!s0'f8g02VFS7C!y12d!#:c$!{O,f0O3!zu$3!$O?4!%mI%2S7DO1S7E!$OB+7D!s>%F!$OE$g02VdS7Gp!$J}'7HQ!&As$1I!s7&!%_X$IQ5OO!%d%+000S7J!$P+/7G!$GJ17KQ3:Q3a!sf'Q!sf3L!sZ$!$G3/7MQ36!sZ-R!sZ3N!sZ$!$Jp/7OQ3BQ!tv,P!sZ3PQ4@Q3_!v]$!%wD=!$Qn?zg02WUS7QQ3z!$QhA!w\$8S7R!w|+f0!wt%1!s>$Sf0!x5&YO1O1!$R:$i2F7!%|$$!%{q$Fi2G!s7%28!s7$Gi2H!s7&9!s7$Hi2I!sY&!$R~$Ii2J!s7&!s{%J!sp'K!s=&!%q`$K!$S<-Q5N!y}-!%pz%KQ4uQ2XQ4pO1S7TO2S7UO2S7VO2g02X<S7W!s[-7VQ4m!#Dy&I!s?,O2S7X!#6N+!sQ%O2S7Y!#EP$!sC3!tK/1\O2S7ZO2S7[O2S7\!tH%_S7]Q7XQ7Y!s+$\g02YHS7^!s4$XQ3fp-0Q7XO2O3Q4w!$U9%32!wI$!w]$!$YC$!$i=$2YnQ3!$gB%O1i2L1y!sJ$L!sP%S7_!}X7!$_T&!u\,Q7VQ7[g02ZLS7!#8H$!s%12r!tO/!s19!sJ$!t|$f!tk%[2S7a!ty+[US7bQ2r!t|&4O2i2M1m!sc$Mi2N1n!s1$N!v`$MQ4zQ7UQ7ZQ!t^81K!t^E!sJ$!t^+Q!tY'Q7bQ1K!tT,!tO%!tJ&4u!$\Z$Q7TQ1\g02\9!$]9%!u~&XQ2X!t>:4x!t8&2Xf0O1!t$&2!$ch%5DO<OBOBS7cO<O6Q7EQ!#4q&Q7HQ!#481!%wq$!yT%d!%wt+7Z!%wt'7[!#3&&S7e!s/'f!%ww/7Z!&+E37g!%wz/!sk,!~8$4S7hQ7KQ7LQ7MQ7NQ7OQ!#4%$7eQ!%x&/!&+PT!#4I@Q!$rd'6HO2S7i!#4O%S7j!%vU+!t$9!&42-!%xi9|!tMG!&+=+0Q1:O1O3!&,/+7kO8S7l!&+IO32f0!uD&mQ1GQ47f2!#Qf+!#M<$32f!|F%MQ64O2S7n!#HJ$!x<%o!wa-!&+_+1!#G:&\O!&Sf%7p!s8,f=!#7<$!%wU'O!#67%!s7%O!#6N$!#75$!#7&$!#6w$!#6l-!#6a,Oi2P!sg&!uf%P!#6x-O4O3O6O8Q1fQ3j!+7a$7qQ7q!#FZ&?Q7qO1S7rg02\^S7s!#>}%QQ1vQ2Wg02]^S7tQ!#EQ$SQ!#ELUP!#EL4Q6aO3Q!#EB'P!#EB'PO1Q!#E=$!s0$d!s0&O4Q6eO4S7uQ72O2Q6?O2O1Q4pO4g02^bS7vQ7qf0O2S7w!#WC%dg02_DS7xf0O1Q7tQ7uQ76O2S7yO3O2i2Q2bs!x~$QO2eQ!#H:+Q6fQ77O4eQ6\Q6]Q6gQ7<Q7@f4!#AU%7t!sI$:O2!s1'!#CF%2O3!so4<!so1!#C?'f0Q3!sf+6!sq,>O2!t]6?O4eg02`AS7z!sq%O2O6O6O6g02`bS7{!sU/!#Dq%7Q7AO3O4S7|eQ7|g02aiS7}!sf$!t,'QQ7uO3S7~!s['?!s/'!#E`'7!#EB,80O3S8!s0$2f0O4Q!tG+QQ7uQ82O4S83eQ83g02c7S84!#[o/TQ5SO2S85!$NT<4TQ5TO2S86Q5XO3S87!sG6ZO2S88!$;M1S89!sQ6\O2S8:Q5_O3S8;!sG6aO2S8<Q5dO3S8=!sG6fO2S8>Q5iO3S8?!sG6lO2S8@Q5oO3S8A!sG6rO2S8BQ5sO3S8C!sG6vO2S8DQ5xO3S8E!sG6zO2S8FQ5}O3S8G!sG560O2S8HQ6!u~$I!sG63O2S8JQ65O3S8K!sG67O2S8LQ69O3S8MQ3bO2S8NO2S8OO2S8PO2S8QO2S8RO2S8!x5$!wn$UO2S8VO2S8WO2S8XO2fiQ84Q87Q8Xfe!s1$9Q8Wfa!s1$;Q8Vf]!s1$=Q8UfY!s1$?Q8TfU!s1$AQ8SfQ!s1$CQ8RfM!s1$EQ8QfI!s1$GQ8PfE!s1$IQ8OfA!s1$KQ8Nf=!s1$MQ3bf<Q1nO4!s$;!uv,!zJ$Q!#58'T!#58VQ!#58C!'8j'!s0$!#58$Q!#58'Q!#58+8YQ72O2S8Z!|&186!tu&8YQ6hQ73O1S8[O2!sL28!sL,7:O2S8\!sG2:!sG+g02cRS8]Q72Q7;Q5^O1O2S8^!sz4<!sz,!sT,b!sT%_!sT4>!sT7g!sT%`!sT4@!t]/dZS8aQ8_!sY$!$dE%1S8!zG$c!sa4B!t7-aQ8`Q!sO%d!sO4D!v2-;Q5wO1S8e!sL4F!sL1|O1S8f!sL4H!sL1=O1S8gO2S8!$HW18J!sO064O1S8i!su4L!sL18O1S8j!sL&3bO2!s$;S8keQ8keg02ebS8lQ8Y!z{%1zQ52!#;B$fjS8mO2S8nQ!%4t$8mQ4uQ72O4Q1zQ!s=/1MQ8[!s=55!y[$!s=5[Q8^!s=6`Q8_!s=6eQ8`!s=6kQ8c!s=6qQ8d!s=6uQ8e!s=6yQ8f!s=6~Q8g!s=562Q8i!s=66Q8jO4Q1|Q8n!}w,!s$5S8oO3S8peQ8pQ8!%`>$zQ32!$pp?!s%~!s%C6!z\$qO1!s$~1S8rO1S8sO2S8tO2S8u!{E$!#TV&5WO2S8vQ32Q5WQ!sM%wO2S8x!sM&4i!v`$!#6S%5HO2S8yO2S8z!sn0!#6f$R!#3M${!#U%+RO!#oM$1!ud$O1S8|O2S8}O2S8~!#:b$90O2S91O2Q84Q2zQ8t!#]b5!'FJ%S92O1S93!#]b+92!s>%4!#Oo;!#NL7!&KN-0p,1Sp+02XO!&KL-!#IYL!#Y<&93Q!tVU!#Ov[!&SqJ!#P%-!xO$95!&SnOS96!tr&4HQ32f1!sl$!#Mo4S97!&SS'!vlfO4Q84Q8xQ91!s/$vQ8w!w$~!w$7!#Rk:!%4JD!#3t21Q!&{0,1O1S98O2Q3x!#a~,3~!&L-J3wQ3xg02h2!xM&!%5f%VO2O3S99!xLR:!&`X/98!&`X&!|r'Pf1!t&$S9!&Y77S9<f0Q2x!%'d$+02\!|T~!|Tu!&^vX!w<$!&Q1U99Q4}Q!}7T=!&^&0f0!&Pl&32Q9;!}F<>!#X:$98!wb$O2S9?!wlk!}T&zQ90Q84Q4iQ8y!x$Y!#7-'4k!%@`'+02:!y\~!y\~!y\W!%T&%jO2!ydR!#8$$5K!ydR@!yd4!tJ$2!#8'$5H!yc9Af0Q4i!win!yY&~Q3b!s/${Q8}!yYb!#`U-p+04Y!y[~!y[<!yXY!#e|-!#=dK|!yI+S9B!xmCQ1dQ7m!#=X%|O2S9C!xV/!#t>'\O1f=O2!vW_O4!#U3,!#DV-g02hUS9D!#T{%U!#T{VR!#T{CR!#T{'R!#T{'R!#T{'R!#T{+9EQ71O2S9F!#6J%FQ8sO!#h2&!#FZ&9DQ9EQ73O2S9G!sO&G!sO>4O2S9H!sO&H!|_$!sO95O2S9I!sO&I!x=%2!#Pf,S9JeQ9Jeg02iYS9KQ9EQ!#PO$4xQ1dO2S9LQ55!#pm%71Q8sO4S9MQ1zQ!s@03!s@&N!s@44Q5HO4S9O!s@45Q8|O4S9PQ1|Q9LO1S9Q!#N$'9RO2S9SeQ9SQ84Q!#>|'1I!wL,!&U@'!s0$!wL%T!wL+TO1Q2Bf0O6S9T!uy&TQ1LQ6:O1S9U!uv%V!zZ$!v[%!t2Z!'J8&O6S9W!t7&WQ1LQ8qO1S9X!t7%Y!t7%S9Z!t:_F!t5%[!t5&[Q!t,'\!t,']!t,^4o!t,%^!t,&^!t,+_!t,'`!#Mi%aO2S9bO!#Vh%jbS9c!t5,f0O2Q9Ve!#v[%84Q9ZQ9b!sR%l:S9d!tW,!sR%Y!sR/]Q9aQ1dQ9d!tt,!sM%\!sM/`Q3b!sM'd!sM0_!sM'!#3&1d!#3,-mRS9e!#3,%W!#3,VT!#3,C!w8D!#3,'f!zi%3S9g!wB&gQ!za%!z^99eQ9f!z9-3S9h!s_&h!w{&!s_@F!sZ%i!sZ&i!sZF!y3$3S9j!sZ&j!sZ1!#3[-keQ9keg02nWS9l!w&&V!w&WS!w&D!&ev'!s0$!w&%S!w&+S!w&-m!#4022BQ9U!#[U$!s=0!&_9%9X!sB6F!s=84o!s=%!#4o-nO2S9oeQ9oQ84g02o`S9p!#p9%UQ9fQ55g030hS9qQ1xg031nQ!$8o$1LQ5]O1S9rO3S9sQ20O4S9tO4S9u!#@Z%!~9&@O2S9vQ1!'PS'9rO!&r\$S9w!#X35T!#X3&xO1S9yQ!#X3+x!s>%z!#V[~!#V[00!#QBMQ!'+o16?O2!#~:+!#ElI{!#Vc&!'2^%!&v5$!sq$!#Ef7|!#ZY/ZO3S9}!#@B^Q9yQ!w#>!&}|-!w384<!$'fa!'/aK!w319rO2O3!&zpO!w9'~!#Zv+!&zE&!z`+!w96:0!#Z~/]O3S:1!w9-!$%PS!s+$!$%E1!#5-+2WQ7tQ9f!#p~$:!$#;%!'Th&:2!tz,O2eg0334S:3Q9fQ9sO2eQ1xp-0Q58Q!}w$Q9tO3S:4g0349S:5!~H00!sJ06O4Q!so%:6O2!$Jf,101eQ9ueQ1nO4g035=S:7!so/!#Bz$!sr$O2S:8Q9tQ1|Q:8O1O3S:9O4S::eQ::g036FS:;p,2fxQ1Qg037RS:<Q4!,Ob$xQ20!s/&42Q1|Q1x!si%=O3S:>!sA$?Q8mO1Q7vQ8m!$$/$1|!s<'!sS%?Q8oQ9RQ:9p+04X!#8%PU!#8%4S:@Q6a!#8&+U!#8&'U!#8&'U!#8&'UO1O4S:AQ6eQ1!&I$%4VQ1pg038dS:BQ7;Q6KO1S:CQ1zQ8mQ6h!'eN%!s4+!+uH':D!s<&8[!sE,4oO1S:E!s7-pO1S:F!s7-qO1S:G!s7-rO1S:H!s7-sO1S:I!s7&72!s/':!s/'6!s/'>!s[,6l!tt/6m!s40n!s40o!s40p!s40q!s4+8d!s/'^!s/'_!s/'c!s/'e!s/'f!s/'j!s/'g!s/'i!s/'`!t6-|!tD0}!s40~!s4/70!xd%!yZ$3!s$IS:J!sA=KQ1|g039mS:L!#H[$75O1S:!#Ki&!#Kr'!#Ka'!#KP'9PQ!#>O4!#e-$8r!y&%N!#>\<!sB8F!s=84o!s=9p!s=9q!s=9r!s=9s!s=9t!s=86i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9!v296!v296!v296!v296!v296!v2:u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=%!#Ex+!s$cS:!|W%qQ9sQ1|Q9q!#8c$PQ1|!#:D%9qO2O1S:Q!sF'Q!#:_$!s%%8m!#Va$:RQ4xO2S:SQ8mO2S:TQ55Q!s4$!s/$RQ4xQ55!sV%!#GI$O4Q4pO4Q76O4Q1|Q:T!tJ%UO9S:VQ82Q3fQ52g03;3S:WQ3j!$9u$2S:X!sz$!s9+Q!sU$O4S:YO2Q1cQ:Xg03<<S:ZQ1QQ!#;x$42Q:>Q:?g03==S:[Q1m!#;@%!#H-$:@O2Q:9O5Q!$;-&8Q:YO3dQ43g03>IS:\Q16!$aH$!&MZ$1!$+0$6f2O1f1f0!$?Y&Q59f3f2O2!s/%1O2O3S:]!#Ac$!sI,!#pN$!s/$0O2!sc&6f3O1!sA$!$au%S:^Q:]!sB&4O1!t$$!sB&g03>g!&9&%3f0n20!#?n&12!s-%0i2R2b!$LP$Ri2S2b!'Sb$S!s+$NS:_Q!uM4:^pB112R!s+$S!s+$NS:`f0Q1<Q1oQ1vQ1mO1S:a!$QW&mO!%xa&59!sK%!uO$Q1<Q:aO2O3d!$Ff%DS:bf4f3!u&&!'bL/g03?KS:c!#Py%Y!#PyVVO!#?v5d!#P|1!sK$a!s0'!#?x$V!#?x'V!#?x$e!#Q#$:fg03@PS:gQ:VO1S:h!xU%GQ1w!ui$xQ!,k`$3ATS:ig03B\Q8og03C!{}$jQ:hO2O2Q20O3S:k!$2Q%!$gP'!'2Y5!v%%DgS:!$tV&WQ:fQ:VO4!$jk4!'4T%4!'4T4vQ7tQ!u5$EkS:m!u5&nO2O1g03FmS:oQ:f!sb$g03H4S:p!sJ&qO!&Z?&O!$my/!$lE/!wn+Z!wnWW!wn7r!wn2!'0m'!s0$!wn%W!wn+W!wn%s!wn&tQ!wa0!w05!%mN%S:u!w32Q!w-+XQ:t!w-:!%oG%4!%o%$S:v!w15tQ!v|%Q:oQ:t!sv&!vj9!$p/@!+Dt%4!+DV$S:w!t:-6L!s@,O!$ncC!+Dp>4!+Dp%S:x!v//!xa1f0!x]3\!x]WYO!#[HBY!xZ+Y!xZ+Y!xZ+Y!#[H+:y!xWC^!uN'z!xW<ZQ:y!xW:\!wC&Z!wC&{!xW5y!xW/y!sv&!xW3!vS0]!vSWZ!|27|!vV2Z!vV+Z!vV+Z!vV+Z!|2%}!vY&~Q:hf1!vY51r!#:D$S;0!vb&_!s5%1!#4H3!vb,[Q:~!vb:!'6e%4!'6G$S;2!vb+1!vb'~!vb/~!sv&!vb1!|3A!+Gq%4!+GS$S;3!|34!+GmI4!+Gm>4a!v#%4O3S;5!|6@!x[+_!x[W\!|0D!'1q'!s0$!xX%\!xX+\!|0,;6Q:hf3!xU86!uE%7!uT&b!s5%8!xU>^!uL&`!uLW]!uLD]!uL+]!uL+]!uL+]!uL-9!z':`!xw&^!xw&:!xw+4!z'&;9!z'-;9!sS%!z'4!vJ47!v;%;!vJ&c!s5%<!vJ>_!vJ&a!vJW^!vJD^!vJ+^!vJ+^!vJ+^!vJ-=!vJ:!'7f%4!'7H$S;>!vJ+!$R]&;=!vJ/=!sS%!vJ0!}MA!+M&%4!+Ld$S;?!}M4!+L~I4!+L~>4e!wS%@O!%9lA!x@19!s\%AQ!s_3!x40b!x4&d!x4Wa!x4Da!x4+a!x4+a!x4+a!x4-B!x4:d!w&&b!w&&C!w&+!$UN&;B!x4/B!sS%!x42!uh-!#4h&e!uhWb!uhDb!uh+b!uh+b!uh+b!uh-D!uh:!'7h%4!'7J$S;E!uh+9!uh'D!uh/D!sS%!uh-!ztA!+PR%4!+P4$S;F!zt4!+PNI4d!zt?!+PNF!w[+!#zu&g!w[Wd!w[Dd!w[+d!w[+d!w[+d!w[-G!w[:h!vS&f!vS&H!vS+!$[q&!u7%h!u7We!u7De!u7+e!u7+e!u7+e!u7-I!y1/I!u%%!y10!uP3!'8<%4!'7v$S;J!uP+=Q1v!#h]$;K!sH,O3S;L!$y`+!su$!s[3!v,+i!v,Wf!v,Df!v,+f!v,+f!v,+f!v,-MQ:C!v,+M!u<&|Q:L!zw%!v2:!%pT%4!%p6$S;N!uU+>Q!v&%!%pP&!{E%e!|2$;LQ:_Q!#V:&6LQ;K!#V2%6K!#V216L!#V2';K!#V2/!|u'i!sM$KQ1ng03I7S;O!s7%O2dO3Q;KO3Q7CQ1=Q;K!sV$!u93l!u9&j!u9&P!u9+@f0!s?,O3i2T1b!x<$Tf1Q6Lf0O6!su5!+Xb%4!+XD$S;!sC+f?!#3;%!+X^&g03IZS;R!#40=!#oa&!'9E$S;S!#403!'9_I4jO1O1S;T!#43:o!#;K$U!#46<f@Q8!~N'!vC/!tW&j!tW1@!tW0rf@Q1tO2S;V!ta,i!ta%WO3S;X!td01rfB!t^%Y!tm&n!s5%Z!tm1S;[O2S;\O2f0!tk$!tF%;\g03J4S;]!xN$f@Q1~p+04gf8Q43O6Q84Q;XQ;[g03KPS;^!y4$V!}F0l!}FWi!}FDi!}F+i!}F+i!}F+i!}F-_g03KnS;`Q:K!vZ&a!}V$;Wf<Q1tO1S;b!|D$=Q;WO2O6Q;X!{P'T!vd$cQ1=!#QV$!tm%!-Ks$;cO!%<e$T!sd'TO2S;!%87$!sb$;TO3eQ1rfA!tG&ef0O6i2U1A!}1$U!ws%f:f1g03M2S;ff1Q1~Q1~Q43f0O5O2i2V2Hr!t6$V!s+$0S;g!$6p&i2W3Hms!ss$W!~+%i2X4__rc!s4$X!sX$Wi2Y4Hinv!s4$Y!%1i$n211100001012!#c\%!sF$Di2Z3Hf!tA%Z!sSE[2H!-K2$[!sRC!{e&!sL&0!sL-122000i2\1e!u-$\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!uy%`i2a4Hsc!$%F$ai2b4Hsc!%;Y$b!#@15!%LJ7Q4!%LK+!%KH?!%JL-ei2c3Hlo!s6$c!#3D$!%N5,NO1O2g03N=S;hQ1x!%MF+OO!%MF%;iQ2!&hw&!~N&xQ6D!vL%Q20O3!&g~&d!#i5$O1S;j!}{%!s@,1f0O3O1!se,!#i{$20!#ie';kQ;j!sF,!#jf$!sF,g03N!y8&!#ig8!uX$!%;^%!t}&;kpB1!s;$1122!$KI'!%Oq$!$5x5!+0i&;lO1S;m!$5x+;l!s>%n!$Nl~!$Nl+!$1W?7i!$`h/S;o!$27&g03O:!swU3zQ7QQ3w!sw+pO6!$2BBS;q!uQ$HQ6Hf0O2S;r!xW'!&gP%3O^!#7o'!#7u&8S;s!wL+ZO1f;!$Ooa!$T-$DO!%,=$xQ20Q;iO3Q2q!$/L&x!#Iw@U!#<m%S!|J$!}'3f1!%V%5R!%\3&!%U~C!t#,!#=TDR!#J^>W!#J^B!s-$TQ!}y&Y!}g7G!}g/1Hf1f2O2S;t!}_&1Hf0f!&kh&!sU$!}W5uQ;t!sF,!}W6P;!}WSu!}W8Q!w%$!}W6Q!}W'vO1S;w!}W-v!s>%x!}W~!}W-!}&,!|iA5@!}b0!$Y:F;rQ1HQ5=f1!$;l0!v;+[O1f<O2S;y!|I_S;z!|L76Y!|LOV!|L&T!|L<!|15!sV,!{{ES!{{?X!{{J!%<'%!%:P&RQ8YO3S;{Q!%YY&!%:J,8Q20Q!%Y#%>O4S;|!s@/g03P[S;}!%YF%!%Yj%;~!sd68gO4S<0Q!%;A+<!s'$2O3S<3O3S<4Q!%Yb'R!%Yb/QO1!s0,f:Q!%Y]-!sB$!%Y]0R!%Y]/;wQ!{jV7RQ!%UH,[O!%UH'!yrY!%T^+Q!%SV%Q!%T;'Q!%T;:Q!}w$<5!$}s+!sc'S<6!#]N$!sC4[O2S<7O2Q7]Q<5Q<6!s+$7Q7^!s/$5!%Ss%<5!%SsA!%SL'!wB0!%SL/!tm$!%SL$Q!%OG%!w2BdQ7fQ7gQ!%N0E!s%/!#7_&!s%/zQ3ig03QMS<8g03R9S<9Q1dg03RbS<:!s1%S!%Rl$MO2S<;g03T4S<<Q1dQ4s!uu$!sY$Q!s9%!$A0&2!s6'BO!zX$=O3g03T]S<>!$Cx$3!,~f$!'/n'X!sw$!s+4!+H{$3O2f6!'0:&O4!s202!sV64!sV=O4f!t<2!s@%f6!sh06!sh1!sj%!t645!t6?O4S<?!+Jqp8!+JqC[!$qO+6>!$qO,S<@!%RlB!$~tWw!t>$yQ1dQ5!$rg+!u6;9O6O7S<A!tY~!tY$4a!tYD:!tY%B!v4~!v4%p!tYD;!tY%C!tY~!tY$19!tYD<!tY%D!tY[|!%#dGZ!wj$DQ4[!$Yd'S<E!$y4,7kO8!s$,!$UkEAi2d4__x!#:L$di2e4__x4!s4$ei2f4__x5!s4$fi2g4__x6!s4$g!s+$9i2h4__p!#=o$hi2i4__p!sr%ii2j4__p!sr%ji2k4__p!sr%kS<F!#6cEGf6Q1Hf1!}H%2S<!$p`+f6O2S<Hf8O2S<IQ1GQ<Hf:O2S<J!s3&<O2S<K!s3&>O2S<L!sd,5O2Q1Hf5!,-m$f6!t,%M!#:s%HQ32f6Q!%[`-!s+D!+TD0d!s+$e!s+$f!s+$g!s+$9!s+$h!s+$i!s+$j!s+$kS<Nf0Q30Q38Q3<Q3EQ6<!%no+!%p0'!%o]&!#^[$!&/}+Jp!#ym$fHp+02Fp+02Np+02Rp!+=,%4[OA!#?#,!$ZXg!%\w+!%\o-7rQ!%\b'SQ1v!$Zu&E!$Zu$<O!%[2-Q!%Z{+Q!%Zv+9EQ76O2O3!#D`%!%Zm0RQ8Y!%Zm/;{Q7<Q<3f6!sp&8\!%HQ+!%Ze$S<P!%Zh/!sj%<!sj0;|Q<2!+Z:$!sd&>!%Zc$8Y!%\U$<!tV6;|!sj1~Q<1!#CyY;qQ;sQ!#Jb`!#Z|'Q<QQ<PO3O1!u$4~!u$0!#G8+Q;zQ1HQ8hQ!u_7<0O4eQ!%]B$;{!%]B&O6O6!%[x+!sO$!%\R'<4O3O4S<ReQ<RQ!%]<1SQ9EO3!sS&<0!s/&!#I/';|Q8!#fM%S<S!%]-0SQ9EQ<SO4S<TeQ<TQ!%]%1V!%]%$<U!%]%=V!%]%$<V!%]%$<W!sG6ZO2S<X!%]%2<Y!sQ6\O2S<Z!%]%$<[!sG6aO2S<\!%]%$<]!sG6fO2S<^!%]%$<_!sG6lO2S<`!%]%$<a!sG6rO2S<b!%]%$<c!sG6vO2S<d!%]%$<e!sG6zO2S<f!%]%$<g!sG560O2S<h!%]%$<i!sG63O2S<j!%]%$<k!sG67O2S<l!%]%$<m!$zZ$<nO2S<oO2S<pO2S<qO2S<!uD$sO2S<tO2S<uO2S<!u7$wO2S<xO2fkQ84Q<WQ<xfg!s1$YQ<wfc!s1$[Q<vf_!s1$]Q<uf[!s1$_Q<tfW!s1$aQ<sfS!s1$cQ<rfO!s1$eQ<qfK!s1$gQ<pfG!s1$iQ<ofC!s1$kQ<nf?!s1$mQ3bf>!%]%I!zJ$Q7tQ9mQ72!%V32<V!sD,!%[H4!zA$!sb':!sD4Z!sb-!%[03<\!sD-!%Zx3<^!sD-!%Zh3<`!sD-!%ZK3<b!sD-!%Z@3<d!sD-!%Z83<f!sD-!%Z03<h!sD-g!sD4j!sD-!%Yu3<l!sD-!%YmG<yeQ<yeQ8lQ9m!zc%8!|q$zeQ<zQ84Q!%R^$!%R=$!%Qz7T!#9W$!%Qz,TO!%6/%<!s'$}!{N&~O2S=0!%Qm-!$t0@!%:[?Q!$uS~!tI<96Q!%Ns1ZO!%Nsh=0Q!%Ns+!tjY:Q!%Jx2^!tka!tW[=Q9>f0Q!%Gc,^!vDhzQ<~Q!%Gc+!yS]!%Gc3<!vG~!vG>@Q!%DT5<!vJg!}'$!s/${Q<|!vJb1H!#H0+Q1OO2!s5,p+04[!v[~!v[<!#MU1!#]==Q<8!#\X&:!s+$;!#\Q%4!%#/$<=O3Q!#\L9!#Y~D!#XmD!#W\D!#VKD!#U:D!#T%\!#U#8=O6Q!#Sa/9B!#SaR!#SY$!#SQ$!#SI$!#SA-!#S9$!#S1$!#S%$!#Ry$i2l4__p!#Sm$lS=1!xXH<GQ<IQ<JQ<KQ<LQ1Gf@Q<M!%Na$6Q8|!#Q~~!#Q~-!s+$lS=2!|E&I!|9,O2!#R>~[OB!};_O!%KG:Q9DQ9f!%Il$=3!%;r$=3!%IC:f!%Il$=4!sO&4!sO>4O2S=5!sO&5!%Il:f!%Il$=6!sO&6!%Il5=7eQ=7eQ9KQ9fQ9RO2S=8eQ=8Q!%H9:!$jVC!%H9&=!,@-%=9!%@N%S=:!xR$!%H1<!t&F!%H1,=;!t/&;!%Es&=<!t/%S==!t2_!%H%$=>!t,&>!t,+?!t,'@!t,^!%H%%=A!t,&A!t,+B!t,'C!#C}$=DO2S=EO2Q1dQ!%G|'V!%FZ%=:!%G%,==Q=E!sM$d!tM,!sM%<!sM/@Q=DQ!%Gw-!sM+?!sM/C!%Gw2!sM+B!%GwCQ9eQ:!%FD'=!%RM%=F!%FDB:!%FD0=!%R]%=G!%EhB:!%FD'=!%Rh%=H!sZF!%FD%=!%Rs%=I!%FD;=JeQ=JeQ!%F?'X!$>l%:@!$>-$:A!$=\$=KQ9nO2S=LeQ=LQ84Q!%Cn'WQ:fQ9tO4S=M!#?F%9vQ!%By7!-3j%S=NO1S=O!u'&2XQ=N!s>%P!#AeT{Q!%@S1!%jXb=OQ!tV>!%@PKQ9~Q!%>&1_!th0!%>#w:!%>#%=Q!%>#0=Q!%>#/Q:3!w|$!%=z,:4Q!%=g'!$w7$!%=Y%:!%=Y8=M!%=Y$Q!%=T'!s\%9O4S=ReQ=RQ!%=1+Q!%=+7!s/9!%=>&O3S=S!s,%TQ!%<u1ZQ:rQ6aQ:s!%;_/XQ1pQ!%;Z%RO1S=UQ:K!$Oc&Q:MQ:OQ:PQ!%'r,:UO9S=VQ<SQ3fQ!%&W3!s@$O4S=W!$39$:XQ!%&R1!tj%!%&M5r!%&M4=W!%&M$Q!$~c<!$k,+[!$I-VXO!$I-B!,#J'!s0$!#6$$X!#7l'X!$I-+=XQ:gQ=VO1S=Y!$~S7Q:iQ:jQ=YO!$~?'=ZQ!$vm0Q!$_n-YQ=XQ=!$Yc+!$xH/!#WJ$=XQ:m!tD&[!$Tt&=X!sd%:p!s@&\O!$}XH:yQ!u20=ZQ!$v4B!tm/!$ur7!te,!$ur&!t]:!$3Z5!$s0,0Q6Sp!$sJ'O!$3&C!,&k9;1O3S=]!$2|<f!${$3^!yoW[!yoD!,$4'!s0$!yo%[!yo+[!yo-^!w[4!uE+!#dB$`f1O2S=_O3S=`!wu<\Q=^!wu/!$7W,!'fc%4!'fE$S=a!y~5^!x7-=^!sv&!x73!vV&;6Q=Y!$yO,!u$+;0Q;4O!$k1<]!sa$!tq,!$wl,!$xx&;6!tW-;6!s\%!tW2!y`7>!y`4!,#}I4!,#}9;<O3S=b!y`@:cQ;=Q=Y!$v|,!v&,!$vs&!,g]$=c!v6>`!zI&b!zIW_!zID!+~r'!s0$!zI%_!zI+_!zI-d!yW:!'cb%4!'cD$S=e!w4+!$vs&=d!yW/!t#$`!w~5!vA2;!$qP@a!v5&c!v5W`!v5D!,#K'!s0$!v5%`!v5+`!v5-f!zs0!$u:+!$vD&=f!us/f!u2%!us0!zq7E!zq4!,#zI4!,#z>4g!z-%gO!$v&C!wO,AQ!sV3!wO0d!wO&f!wOWc!wOD!,#G'!s0$!wO%c!wO+c!wO-h!z^:!'bT%4!'b6$S=i!vy+!$uy&=h!wi/h!sS%!wi2!uh-eQ;G!xc0!$s%+!$t1'G!#4X-G!s\%!sx-!xa7J!xa4!,#&I4!,#&>4k!$soNgQ;M!uQ0!$lI+!$r#0j!x\Wg!x\D!+~v'!s0$!x\%g!x\+g!x\-j!wy/jp+04h!w#1!u6%!$kO+!$qe$RO1S=kp!$kW,S=l!$qe2!s[2!uk+k!ukWh!ukD!,#|'!s0$!uk%h!uk+h!uk-mQ=U!uk+m!u<&!$qe8!$ks,>Q!uh%!$ks&!xy%!$qK$=l!$qK/SQ=k!$qK&RO!$qK1S!$qK'=k!%HW0=n!zT'!$qN$RQ1nQ!$qI%R!$qI$=kO3S=o!$hz%=k!sT$!}a3!']m%4!']O$S=p!u:+!$qL%!']h&!wv$Tf1Q6S!$qG,!$p8,?!|Q&!$p8'!$q$?o!tF&!/AV$S=q!}A4m!}AJlO1O1S=r!}D:51!}DA!$p}-!ut/!tT&!'`_1!$p}/;VQ;cO3S=s!tH0!$p[&50!#8I$t!tK1S=uO2S=v!$p[1=vQ!$pV$n!$pV'i!$pV,=sQ=uQ!$pQ7n!|2Wk!|2D!,,R'!s0$!|2%k!|2+k!|2-wQ!$pA&cQ!$p:+cO2S=xO6Q=s!zA'r!x&$c!$p=1!%iB%!yw%!sd&=r!{q&!s\$=rO3eQ!$p,$!{f$UQ!$oK+!s7$!$oD%!s+$!$o<%!s+$Y!$n3GZ!sLH!$o#c!tl$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!$cn+Q!':q&=y!ut+DQ6X!s3-!$nwJ20!$nwWm3Hh!#oT$mf0O1n200212T!uR%2!u[$!s'$i2n2b!uZ%n!s+$Ti2o2F!-S[$o!}v$2;Q6CO1Q6V!td$x!xP$!$^0$Ff0Q!}O$3f0!xr$x!$pz%!}d%!s9,2!sN&2n01!tU%!$]g$!t@$!sw/Q6V!sx&!$_1LQ!#4D%O!v&$!vc3f1!'?x5NO!$qX$!$hr5N!$hrK!wT5O!#5TIN!#?o>S!$`'JA!st&!'Hv&Q!'L9&!s>13Q6MO2!ur,M!sU'!'L2$!sX/!v5&!%7`AT!w6&R!w69!vs-=y!$lXHR!vVJQ!vV?V!#CGC1!uc0!$wL%3S=z!$BD%7~!$c_,8Q42Q79Q7:!$c7,={!sE0!$cV2=|!#`$'3S=}O3S=~!$c2+Q!$c2/PO1!s0,f9!$c2/!sB$!$c20Q!$c20mQ!$vOU!$c20Z!$c2lP!$c23P!$c2:PO1O2S>0!$7'+!sc'S>1!#J_$!sC4[O2S>2!$c2$>0Q>1!s+$2Q7^!s/$0!$c2%>0!$c2J!wB0!$c2/P!$c25!w2A!$c2M!t5$!$p?Tp!$V4+!'04P!yV$f0!{L%>3Q!'/[B]O!'/[%>4!s8,!'/[$Z!'/[&!s+$!$QL~!$QL,RQ!$QL$8Z!$QAA<Q!$Q99QQ7u!$Q9/7~Q={Q=}f5!$N@+!',w%!','%7u!$QD,>5!$NX1!sw$={!sw1!~T+f!%n$&7yQ>5!$R#/!s_%|!$NZ+7~!$NZ&!''P1!$NV'=~O3O4S>6eQ>6!$NV%;!#4/&=!$pm&={Q80O3S>7O3S>8!$NA0RQ8YQ>8O4S>9eQ>9Q!$NA1U!$NA$>:!$NA=U!$NA$>;!$NA$><!sG6ZO2S>=!$NA2>>!sQ6\O2S>?!$NA$>@!sG6aO2S>A!$NA$>B!sG6fO2S>C!$NA$>D!sG6lO2S>E!$NA$>F!sG6rO2S>G!$NA$>H!sG6vO2S>I!$NA$>J!sG6zO2S>K!$NA$>L!sG560O2S>M!$NA$>N!sG63O2S>O!$NA$>P!sG67O2S>Q!$NA$>R!$$r$>!wt$!wU$UO2S>VO2S>WO2S>XO2S>YO2S>!wR$[O2S>!w1$]O2fjQ84Q><Q>]ff!s1$>Q>\fb!s1$@Q>[f^!s1$BQ>ZfZ!s1$DQ>YfV!s1$FQ>XfR!s1$HQ>WfN!s1$JQ>VfJ!s1$LQ>UfF!s1$NQ>TfB!s1$PQ>Sf>!s1$RQ3bf=!$NAI!zJ$Q<O!zI1>;!#MT%9E!$N95>=!sD,!$N94>?!sb-!$N93>A!sD-!$N93>C!sD-!$N93>E!sD-!$N93>G!sD-!$N93>I!sD-!$N93>K!sD-!$N93>M!sD-!$N93>O!sD-!$N93>Q!sD-!$N9G>^eQ>^!$N9$E!z[%8!|i$_eQ>_Q!$N9FS!#6L$`!#=o+S!$N9&>!~N$b!{F&cO2S>d!&y$@!%$i$2S>eO1S>f!$'x+>e!s>%g!$Do[!$'x+!&b?b>fQ!tVV!$Nu4!tVb!$Nu'>dQ!$Nu'!tjZ!$Nu4]!vC~!vC>!$Nu4]!vDhzQ>cQ!$Nu'!tkY!$Nu8;!vG~!vG>!$Nu7;!vJg!}g$!s/$`Q>a!vJb!#EE-p+04Z!vL~!vL=!#Hkb!&knH>3Q!&kd9]!&kd}Q9DQ9m!$GC$>!&]G%>h!$Fr:m!$GC$>!&]<%>i!sO>4O2S>!&]1%>j!$GC:m!$GC$>k!sO&k!$GC5>leQ>l!$GC$m!$GC$>meQ>mQ!$GC:!&KmC!$GC&>n!tF&n!$GC&>o!wD$!$GC<!t&F!$GC,>p!t/&p!$E5&>q!t/%S>r!t2_!$GC$>s!t,&s!t,+t!t,'u!t,^!$GC%>v!t,&v!t,+w!t,'x!#=/%yO2S>z!$GC1U!$E~%>o!$FM,>rQ>zQ!$GC-!sM+q!sM/uQ>yQ!$GC-!sM+t!sM/x!$GC2!sM+w!$GCG=K!$GC&>{!u]&{!$GCB=K!$GC/>|!s_&|!$FgB=K!$GC&>}!sZ&}!sZF!$GC%>~!sZ&~!$GC;?0eQ?0eQ9lQ9f!$F}$?1eQ?1Q!$F}-VQ=K!$F}$?2!$F}A!/V3%S?3O1S?4!#B'+?!-YU$?5!$F}e!$__b?4Q!tV>!$F}^!$fn0!$F}w=K!$F}$?6Q6?O2S?7!$G$'?6!$G$3=K!$G$;!xD$!$G$&!s1%!$G$3?2!$G$2!s\%9O4S?8eQ?8!$G$:42Q:=O3S?9!$FW2YQ:dQ6aQ:e!$FW/W!$FW,NO1S?!&YO&!&[30!&Z~4!&Zv'!&Zn'!&Zf'!&Z^'!&ZVF6hQ6kO1Q!&WM=?;!$H8D?<Q>8!$H87!s@$O4S?=!$H8:!vK%!$H85d!$H84?=!$H8G:tQ:gQ?<O1S?>!$Fb>?>O!$Fb'??Q!&AZB?<!$Ds+!&A@8m!tD&@!$%q&!&AH'p!s@&AO!$FbH=XQ!u20??!$HQC!tm/!$HQ7!te,!$HI&!t]:!#n{5!$G\/6Op!&>j'O!#n1CY!#n1/!$Hx0!u{1!$FT-:~!uw4!$G70!uw0[!sV$!uw,!$Ha/!wf&~!uw-!&<k&!uw4!wE'^Q?>!$DJ,??!uO&;0Q=_O!$9Z<\!sa$!tW,!$E{,!$DJ&=^!wP/!$E{%!tW2!$6t6:!wH4^!wHJ]!$DJ98!#rJ4S?BO!$DJ29Q?>!$DJ,!v&,7Q!&8gA;=!w[0!$F\+!&:C'=!v&-!&6w&!v&4!tE2;Q!$E]A=d!wI0!$Cm+!$@x'd!wI/!$Cm%!tE0!wG7C!wG4b!wGJa!#vt>ff1O2S?C!wS7D!|'1!u|/AQ!sY3!u|0cQ;D!wC0!$C-+!&6-'D!wC/!&3D%!u|2!$Au/=h!vv0!$@,+!$?3&=h!vv/!$@,%!sx-!vt7H!vt4f!vtJe!vt?j!vt%E!vt7FO!$?97fQ;I!vQ0!$@v+!$?9&;M!vQ/!&,]%!uW0!s`%!$?s+!$=c$NO1S?Gp!&,F,S?H!$=c2!s[27tQ=jQ?:O!$>z1!$<5:!$>J+>Q!t:%!$>w&!ux%!$<5$?H!$<5/OQ?G!$<5&N!$<52O!$<5'?G!&-Z=N!$<2,N!$<2$?G!&-U'?G!sQ$!tr%!$;=+!$;m%!$;<&!v$$Tf1Q6O!$;m-!$>Y+?!y3&!&'N'!$;m4!$9},!ya'!+s^A;c!yU5!$9n2!#:A-!&,:/!uB-!t<&!&-k1!$;;3TO3S?I!$;;2!&-S2S?JO2S?K!$;/1?K!$;/%mf@Q1!1L<'}O3S?L!y0$!$;=,?IQ?J!$;=8m!$;=VjO!$;=Bj!#S1'j!#S1'j!#S1'j!$;=+?MQ;`Q?;!&'B$?N!{E$;TQ;bQ;dO6Q?I!&+T&!wl%c!$;=$=r!y;'Q=x!v['c!x0$!$;%1!v}$f:f1Q;ff1Q?L!&'~-!si$!&'x&?O!#RT&!sa$!$;S~!$;S~!$;S9i2p2L!s|%p!$9=&=zO1Q!+RH'!+O^&!+QW/!s;+1HQ5=!$'[/6YO3Q=yQ!+R11R!sX7!00i%!$4t>X!#Lu%V!|E$!}r-!$4t'!%q78V!#8nIU!#8n>Z!$4ZE!#py/!vG%!%qE0UQ9fO3S?P!$4d+!$4N'!%ph-42!%ph-?Q!$4R,?RO3S?SO3S?T!$4W+U!$4W/T!$0;'TO1f=!$4W/!sB$!$4W0U!$4W-S?U!%7yY!$4Z0^!$4ZbS?V!$4]+T!$3x&?W!$4`+T!$4`-!%DS2!sT%XO2S?Y!sF8[O2S?ZO2S?[Q7]Q<{Q?X!s+$ZQ7^Q<{!sX$!%p`${!$4TJ!w?0!$4T/T!$4T3S?\!w/C!$4W~!%e}E!']h$@!%d<&?]!$5+Z32f0!$H+$?^!$5%CaO!$5%%?_!s8,!$5%$^!$5%~!$5%:VQ1vQ?7!%_<?=K!%_<3S?`e!~W1Q77O4S?a!$46&?PQ={Q?Sf9!$5//9!+;4+9!+;4,S?b!$5/1!sz$={O4eS?c!sz,;~Q?Rf4!sz46O2S?dQ!sm9;~!sm$!ti-!#3{+!+<'$?!so'8gO2S?f!$7[/!sj$?Q!$6%+?PO2S?g!%]^4!'=2&!$6-$?TO3O4S?heQ?h!%]^2VQ=KO3S?i!sV&?Q!#6$+>7O3S?jO3S?k!$6>0VQ=KQ?kO4S?leQ?lQ!$6>1Y!$6>$?m!$6>=Y!$6>$?n!$6>$?o!sG6ZO2S?p!$6>2?q!sQ6\O2S?r!$6>$?s!sG6aO2S?t!$6>$?u!sG6fO2S?v!$6>$?w!sG6lO2S?x!$6>$?y!sG6rO2S?z!$6>$?{!sG6vO2S?|!$6>$?}!sG6zO2S?~!$6>$@0!sG560O2S@1!$6>$@2!sG63O2S@3!$6>$@4!sG67O2S@5!$6>$@6!#om$@!s;$8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2fnQ84Q?oQ@A!$6I$?qQ@@!$6I$?sQ@?!$6I$?uQ@>!$6I$?wQ@=!$6I$?yQ@<!$6I$?{Q@;!$6I$?}Q@:!$6I$@0Q@9!$6I$@2Q@8!$6I$@4Q@7!$6I$!u3$fA!$6>I!zJ$Q=Q!zI1?n!#\w&f!$6>5!z9$!sD&!$6>4?r!sb-!$6>3?t!sD-!$6>3?v!sD-!$6>3?x!sD-!$6>3?z!sD-!$6>3?|!sD-!$6>3?~!sD-!$6>3@1!sD-!$6>3@3!sD-!$6>3@5!sD-!$6>G@BeQ@BeQ8l!'+'%Y!$6>$@CeS@DQ@CQ!$6AF!/g>$@E!#?_+W!$6A&@FO2S@G!{I&HO2S@IO2S@!yj$!$6D:!,qg$2S@KO1S@L!#s?+@K!s>%M!$6De!$3#b@LQ!tVV96Q97Q:!#D__O4S@!}U$8xQ@!+F<$vQ8w!t`[!$6:4a!v9~!v9>!$6:4!tWbO4S@O!v>$zQ@HQ!$6='!tnY!$6=8?!vJ~!vJ>!$6=7?!vMePQ84Q!}f$!s/$EQ@F!vMb!#F\-p+04!%cMaS@Q!t_Z!#JWW!#J&,!$6CH?^!$6C:a!$6C~9DQ:t!$6C$@R!$'q$@R!$5r9:t!$6C$@!/`r%@S!sO>4O2S@!'v&%@T!$6C9:t!$6C$@U!sO&U!$6C5@VeQ@VeQ9KQ:t!$6C$@WeQ@WQ!$6C:!'7lC!$6C&@X!tF&X!$6C&@!'vZ%!s|$!t&Z!$6C,@!+kG%@Z!$45&@[!t/%S@\!t2_!$6C$@]!t,&]!t,+^!t,'_!t,^!$6C%@`!t,&`!t,+a!t,'!$LL%@cO2S@d!$6C1Y!$4~%@!'w2-@\Q@dQ!$6C-!sM+[!sM/_Q@cQ!$6C-!sM+^!sM/b!$6C2!sM+a!%V`Hy!$6C&@e!u]&e!%V`Cy!$6C/@f!s_&f!%V+Cy!$6C&@!'w;%@g!sZF!$6C%@!$@m%@h!$6C;@ieQ@ieQ9lQ=X!$6C$@jeS@kQ@jQ!$6F-ZQ:y!$6F$@l!$6FA!0^p%S@mO1S@n!#B,,m!s>%o!$6Fe_!#;NbnQ!tV>!$6F^bO!$6F~!%VE$y!$6F$@p!%VE0@p!%VE4y!$6C;!'Du$!%VE&y!$6C7@l!$6C2!s\%9O4S@qeS@rQ@q!$6F>>O3S@s!$6F2]Q:|Q6aQ:}!$6F/[!$6F,PO1S@tQ!$4eF@uQ?k!$4e7!s@$O4S@v!$4e:!tj%!$4e5|!$4e%S@w!$4h,@v!$4hG=^Q:gQ@uO1S@x!$4h>@xO!$4h'@yQ!%MfB@u!$-O6!%ML,:m!tD&zO!$-W1:p!s@&{O!$4hH;6Q!u20@yQ!'Dr0!tm0]!sV$!tm,!'FP/!#}J%6Q!te,!%Mb&!t]:!$0FC!tC$!$0F'!$/S1!u:,=!u:4!%MZ0Q!$/N3!u:/>!u:5=!u:/!$/N%!u:4!xt'dQ@x!$4',@y!#S?%;0Q=cO3S@|!$/c@!x]/!$/c+!$4-'d!tZ-!$/c&!tZ2!$/eC!t;$!$/e'!$-f1:cQ;BQ@x!$3;,!u:,7Q=gO3S@}!$-y@!vn/!$-y+!$3>'D!vn/!$-y%!u:4!tH2!'FR&!-&P%S@~!tQ<dQ=h!ve0!$/R+!$3J'h!ve/!$/R%!tQ0!$/TC!t9$!$/T'!$-U1!u10AQ?EO3SA0!u$<gQ;M!vS0!$-{+!$2N'M!vS/!$-{%!u$2!sx-hQ=j!sx0!$-^+!$2N'j!uz/!$-^%!sx-!ux7P!ux4j!$'kAWO!$:Y4Z!$265A1!$268jQ;_!u?0!$+$+!$26&?!v9/?!v9$k!u?1!$,x2!$26$PO1SA2p!$-$,SA3!$261!s[37tQ=wQ@t!vV+w!sf&!$26&SA4!tE2!%Cl+>Q!t=%!%Cl&!$29-A3!$29/QQA2!$29&P!$292Q!$29'A2!$29=P!$29,P!$29$A2!$29'A2!sQ$!tr$!to&p+05!/Ed%4!/EF$SA!#~Y+!$2S%!/E_&!vE$TSA6f1Q6Qf!'9f650!ss&n!ss&7!ss+?!yU&n!vK'!%G_>5!,y0%5!,xj$SA8!zE35!,y+I4oO1O1SA9O!%G_9!,y/9SA:!$3M6!v</!uG&!/Hv1!$3M2!tW+n!tW%;O3SA<Q!%Gq7!/H|5SA=O2SA>O2SA?!$3h/A>!$3h$51f@Q!$3Z$l!$3Z,A<QA=!$3Z751!$3ZVn!$3ZCn!#PH'n!#PH'n!#PH'n!$3Z'Q!$3L%A;!%Gn+A;O2O6QA<!zj'9!x6$c!%Gk050!%Gk5A9!|<&!s\$A9!$3h3!$3>$SA@O!$3A~!$3A~!$3ACq2L!v3%q!{o%!$28,S!$2j$!#z7&!$/`-<2O3SAA!$/-Z?UQ?VQ!$,%8?YQ?[Q!$'&lQ<FQ!&b#eaO1fKp+02Ip+02Qp!0/t&]p+04^!&b#{?`eQ!$$H2<2Q!$#^1<1Q!$#%-!&]V+!$'f$?fQ?d!#~v4!&]U$!#~kDA!,;f$ABeQAB!#~k%!#~['<0Q?jO3SAC!#~M5ACO4SADeQADQ!#qu-@JQ!#mH-!#j3-!#fp8!#e:Z=1Q!&<e3aO!&<ed!x|B!&<em!#c+&!#by%!#Yo$!#S\B=SO3SAE!#S\Q=U!#STGAFQAC!#ST7!s@$O4SAG!#ST:!tb%!#S8/AG!#S8MAFO1SAH!#S8>AH!#S8+AI!#S8CAF!#S8D!tD%J!#S85!s@%KO!#S8K!u20AI!#S8C!tm-!#S88!te,!#S8&!t]:!#S8CSp!#S8I!u:3!#S8B!u:/!#S87!u:-!#S8%!u:4!xt'dQAH!#S8,AIQ!#S&B!xO/!#S&7!xG-!#S&%!tL2!#S&C!vX$!#S&@AH!#S&,AIQ!#RtB!vR/!#Rt7!vR-!#Rt%!u+4!t:+!#R]A!v@/!#R]7!v@-!#R]%!t:0!#R]C!v>$!#R]=AIQ!#ROB!v-/!#RO7!v--!#RO%!tr2!#RO2!sx/!#RO7!ul-!#RO%!sx-!#ROC!uj$!#RO'!#Qh?!tX/!#Qh7!tX,!#Qh&!tX0!x$%!#Q3-!%pk$!#Q`+L!#Q`G!%r#%!#QK?!t$%!#QK7LQ=nQ!%p]-!#OU$!%ot-!#O;0!vA$!#O;=!#Ny0S!#Ny/!#MzF!t-$!#Mz'A?f0Q!#I@~!#I@~!#I@D!sp$qf!%hO>!sO$!%hI%!sU$p!sU$1!sT$12!sT&12\1112N!sN'21!%gT%IQ20O2!%jv+i2r3Fn!%i5$r!spL!$V#?!0|-%4!0|-84!0|-$4!0|-I4!0|->4!0|-Cei2s4C18!vU%si2t3Ww!']~$ti2u3P2!'1<$ui2v3P2!&]2$v!x9+0!x_9i2w3P2!'1h$w!xf7!sS1x3P2!#N]$x!yaCi2y3P2!u5%y!sSEz3P1!$OS$z!sSE{3P2!+G?${!sSE|3P!$,W%|!sSE}3P2!s3%}!sSE~3P1!&aZ$~!sSD302P!sR$30!w,D312P!vW$31!sRE22P!vV$!,t^&!sR9!|/$332UWpB2133i343UPV!s3$4i353UHD!s3$5i362UI!s2$6i374UPV2!s4$7i384UHD!s4%8i392UO!s2$9i3:4UPB1!s4$:i3;4UST8!s4$;i3<4UST!sB%<i3=3US!s3%=i3>3US!sN%>i3?3MZm!s3$?i3@1!}X$3@i3A3MH!s>%A!s9'B3MP!s9%B!s9'C3MW!s9%C!s9'D3_H!w:%Di3E3HGR!s3$Ei3F3_H!vT%F!w$EG3_H!yW$3G!sSEH3_H!}2$3H!sSEI3_H!}2$3I!sSC!~#D3J3_H!~a$3J!sSEK3_H!~#$3K!sSEL3_H!zN%L!sSEM3_H!}R$3M!uwEN3_H!s3$3N!sSEO2_H!sR$O!{PEP3Hfl!xv$Pi3Q4RODP!s4$Qi3R4RODS!s4$R!s:%!s2%i3S3HIN!t0$Si3T4HOUT!s4$T!ulEU5Hstrm!sU$U!uAEV3HPB!sS$V!sSEW3HHD!sS$W!sSEX3HPV!sS$X!sSEY2HW!sR$Y!sREZ2HS!sR$Z!sRE[3Hsp!sS$[!sS=i3\2RF!wB$\i3]2Ch!s2$]i3^2Cp!s2$^i3_2Cw!s2$_i3`3Hol!s}$`i3a3Hao!s3$a!weEb4Eout!sT$b!sTEc3Ein!sS$c!ubEd2Lh!sR$d!sREe2L!v5%e!sREf2Lw!sR$f!{TEg4HGO!#6-$gi3h3HR!s3%hi3i2HC!sm$i!s+$Ki3j2MF!s2$j!tSC!sL$L!sLH!~JFk3HR!tY%k!sSC!wiC!sl$N!sLHO!x]El2Zs!sR$l!sxH]!v/H^!sLH_!xJC!v{%i3m2MP!s2$m!w/En2M!}`%n!tRH!#6xEo3Hpb!sS$o!syHO!syEp3Har!sS$p!sSEq3Hsc!sS$q!sS'1!{s<r4El!,~b$3ri3s3Eh!s3%s!xxEt3Ew!sS%t!sS=i3u3HS!#<'$ui3v3HRZ!s3$!#H;D3w2H!#8E$!#H:'10!u>;x3Hlk!sS$xi3y3HRG!s3$yi3z3HDI!s3$zi3{1X!s1${!t2$Mi3|2m!#<n$|i3}4reg!uH%}o").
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
