(*                SPEED edition (             ,           ) of D17b/D6U/DeflStored6u_8.v md5                                  (     's): proof-only (    ): text-local symex_open / ob_* / run_open_gen (the open-assert method of this family's Lmatch6u_run edition, over this text's own run_gen pv list and dsVB): pro_blk's two run_gen 60 and epi_blk's run_gen 20 leave symex's five side-condition asserts open, each closed in its own sentence (last goal first), the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); pro_blk's two FRMS proofs one frame cell per sentence (the same frame_cells8); statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the prologue (entry ->
   +0xa4: the frame (ra, s0 .. s11 at sp - 8 .. sp - 104, and flush - 4 at sp - 112, the frame cell the fin tests
   flush == Z_FINISH on), min_block, used = avail_in, the register invariant HREGS) and the epilogue (+0x734 -> ra).
   Kit from DeflStored6u_1 (                  ). *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6u_8 () := KReplay.lz_vm "#%@KC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2leC:!vf[ZlibSpec6zmodel<DeflateStateCds_pending_buf_size!tT>t!sB<3pow!wG@1!u7y;cs_avail_in!t0y7ds_strm!t+\4D17b3D6U9DeflKit6u7DI_init!sze>DeflStored6u_1?DSTORED_FRAME6u!t/t<!t/,!t+g!v1,2DI!|r_7BitsLib2BR!tde6Segs6u8s6u_segs!u^pFd!|S=mul!{'y>ds_lit_buf!~A$!uGoRZ!u&y9ds_window!~7}prev!t+}headI!#5k>0!vX~_!xW`!t-@<ds_hash!t1$!#>99x!#>S39Datatypes6option00I!#>[Z6CatSim6msteps!#?Lgmkst!#3Ak7s6u_romC<!#6~p83FXG4Walk4FRMS!#8,s5HREGS!x#<4bool00!#7O^9!#AC$Tac6reg_inK!t;<list!#C?3!sF31K!t{A2!t{_6MemRel9!s7$_out!v8=prod00K!sFA1!#8I<sub!#;Ff6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#4Gk9TreeM!s0$tree_len!t{i9dsl_pendA!yXf6mapped!tgh8dsl_SIZE!sth=p!#Iw-C!#Kc7notK!#7rB!|vg5cell!x+i8p!#>z%!u/<3na!#3d>!sE$!#K{l6ZIface7arr_len!s~xge!~Vi6p!#AN$!srjhea!{_aZ!#4>&z!#4>q6p!#O@$!tkg9zsl_inpu!#?'e<DeflBlkApi6u:zsl_outA!#N-p6RZmisc!syo3CST!usr5rod!unq3GDo!#5<75proj1!t9e:TreesRod6uAtrees_rod_clear!u@g!v=0;got6u!t'%!uK=2!#3tr3arr!#Jxx8cs!|S&!#A_;ad!#SG<6of_natC!#:K;length!u2y:cs_out_!#Pa{<!#^&'out!x]86eq_ind!|>o<region_facts!#6$g6zp!#Eyc!sr'5zp_in!sq`!}e'@!#C%$!}d$apart!~ip3!#^mg!sw-9trod_ok6u!{t34Znat5Nat2Z9is_nonneg!|A<>pow_po!sN'!#T|7!#jE$!#hm<:pow!t6'!#3qq6wrap3!#4pl:!|_&Blk3MIN!#m+72eq01!#OP;:comparison!v1>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!uG$!#X~=!#RH$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Wz=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#YBA1!sxA=!sx0C!zN<4find!vDE!vgF7!#b[8or!#]:`!#8b'5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@DeflSlow6_1_free6wf_lbs!#3l?3!sD@!|SF5!u&k2!u&$4hide!syq6hidd!#TP]!#Az59dsh_flush!s|o8!#@?%i!|x6;ZifyClasses;rew_iff_rev!#Dd2Peano2lt!siB5mkrelI!#Xz?0!#?n=6inj_lt!#6?H5!#I5;3fs!#Fv,5Lists7ListDef3nth!xwe!#Mo%!xw$3ZRF!tY=snd!$+e@;bv_unsigned!#O]q6zrh_S8!#Lu<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!#y'|7NZF_rn!#Ot<3eqb!tM}6F4!tL$!#}Cc9u64_rang!$-He!#{H18ds6u_pb!#X:_!#o6%4cell!tpe4DS6u;!tf$!$'\a!sy19!sy$strm!#Q}<add_0_r!#ZKg<zsl!$<[+!#F:swsz!#B=oapart_ij!#AR59SatDivModCZ_mod!#XK%!#XR&!vK^:FillWinMem5!#\t$!#@bo:zr_!#`_$s!xb<8ltb_spec!#Cv;8BoolSpec!#XO=3ltb!#c&78!#c&$_r!sa<9mod_small!#JnD4!xa\!#\_9:!#\_$_mo!#h5=ltb_geK!#Ea96Forall02I!#3I^!$/N$8sidecond!#R0`!st+c_deno!#eS_!$18+3mkE!#GH<app!{p`!$Ld+6szwrap!u'i6NoVa!$#L]!#4-73dfF!zHl!#lc/?ds_dyn_ltree_fc!t4~yn_d!t4'!y6iF0'K!{jo1K!$XR?5Instr;branch_!sX&!zAi4e!#`G$!sto!uDU!tNq;!wbp3!stf6!#::$!w|a!th45!w-T5!w-p3!$X#?3!#fkE7!#Y0H1!#d=75False!#96`!$\q-ed!u$F6!#Gee<cell_read_a!#]8B9and_morph!sOB6eq_if!$:G88!#^d$fl!sjCmkapp2!sLB3in!#Dj68ZifyInst7Inj_Z_Z!#_bDapp!#MJd3rdn!$<tC1!$h3:?!s<26BvBase=bytes_le_to_Z!#AGB1!#@Qe9scs!#@Rn=!tj%_of_rev!#x^73and01C3!#`|$7tactics<f_equal_hel!#@%i7pins_okI!#4+n!~Vlvv!u\i8vb_goal!$I:l;LmatchModel8wb!#Upa!t+@p!t+'!vsi3vf1!vtjf!vt'!zIirg!su$I!#=kl!#L/f7flat_ok!sqf6sok_ok!#5GJ>Riscv!sE+8store!tXb!w5,>symex_!s{'I!#q]8e!#psEe!#9EA7!#rl%!#R;<to_na!#6\i8!y]&!zTj;!vE&ou!$:Cf!#a014dsCu!#EOe9sym_state!#KDq=!stp<!~9gsentry00K!srm1I!wIp!#3|f3run!{#j!uZ$!ti%!$lH=N00!#yS@5bv_eq!#6Ofregs!#6Oj_reg!#9vjchang!$^0`!st-sr_pi!$`g`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#H%d!vF+_lo!#rI\7CatExec6wbytes!#K]RZ_to_le_!sc%!#m+m9DI_st_top!uQdD!$P[$_!tz0!$E#9x!#MRa!#SW$@cell_write_other!#z]qB!t--same_at!#lq;tra!}Fh6s!$c?c!#;a,<!#h8$!#n<$!#oB<opp!#nYD6!#4jh:!$u=$_!$r?a!xq'!s7$_out_!|h&!sze>!sz,refl!ttgsub_franges_here".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DSTORED_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).

Let HL : ZRH6u DSTORED_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant (set by the prologue): s0 = S, sp, s1 = flush, s6 = S + 5928 (matches; insert at 4, bi_valid at 12,
   high_water at 16), s7 = used (avail_in at entry, lw: sign-extended), s8 = min_block, s9 = 0xffff,
   s10 = (flush <> 4), s11 = flush ^ 4 *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: s9 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: s6 = (flush == Z_FINISH) *)
Local Abbreviation HREGS := (DeflStored6u_1.HREGS S ds flush sp).
Local Abbreviation HREGS_via3 := (DeflStored6u_1.HREGS_via S ds flush sp).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof. destruct (flush =? 4); lia. Qed.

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
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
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
   run_gen's tail on their leftovers (ob_tail); run_open_gen = this text's run_gen (its vb dsVB and its pv list) over
   symex_open. The engine is unchanged. *)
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
(* this text's run_gen over symex_open: the same arguments and the same fresh names R HR Hfr Hms; goals 1-5 = the five
   asserts, goal 6 = the run goal (run_gen's tail leaves it alone: it holds HR : regs_ok ..) *)
Local Ltac run_open_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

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
  unfold DSTORED_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSTORED_FRAME6u, DSTORED_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P24 := fresh "P24" in let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P22 & P23 & P24 & P25 & P26 & P27);
  pose proof NZF_rng; pose proof F4_rng.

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
  destruct RF as (Hsp & HS & _); unfold DSTORED_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
(* the saved registers: ra, s0 .. s11 at sp - 8 .. sp - 104, and flush - 4 at sp - 112 *)
Definition FRMS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + 104) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + 96) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + 88) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + 80) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + 72) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6u_segs m (SP + 64) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6u_segs m (SP + 56) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6u_segs m (SP + 48) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6u_segs m (SP + 40) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6u_segs m (SP + 32) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6u_segs m (SP + 24) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6u_segs m (SP + 16) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6u_segs m (SP + 8) 8 (bv_unsigned (getr regs0 27))
  /\ cell s6u_segs m SP 8 flush.  (* zlib 1.4: sd a1,0(sp) stores flush itself; 1.3.1 spilled flush - 4 *)

Ltac di_top8 HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top8 HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DSTORED_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

Ltac frame_cells8 :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac agree_tower8 :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower8 | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

(* zlib 1.4 (                  ): s9 = snez(flush) and s6 = seqz(flush - 4) against NZF / F4: by the six flush values *)
Local Ltac fl_reg HR :=
  lazymatch goal with |- getr _ ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A;
    let E := fresh "E" in
    assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia;
    destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity end.

(* ------------------------------------------------------------------ *)
(* the prologue at 1.4: entry -> +0xa8 (the loop head; the `j` at +0xa0). The 13 saves, then `sd a1,0(sp)` (flush),
   s0 = S, s8 = min_block, s7 = used, s9 = snez(flush) (re-read from 0(sp)), s5 = S + 5928, s10 = 0xffff,
   s11 = 0xfffe, s6 = (flush == Z_FINISH) *)
(* ------------------------------------------------------------------ *)

Lemma pro_blk : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  5 <= ds_pending_buf_size ds < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm ds) < 2 ^ 32 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_stored) : word) mem s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) M s6u_rom)
    /\ DI M M ds /\ FRMS M regs /\ HREGS R
    /\ (forall r : reg, reg_in r [2; 8; 10; 11; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 112, 112)] mem M.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflStored6u_8 ()) [] "#Dm8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3O2g006mS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gp,5flush!sl12!sl-!ue,J!si-J!si/2sp!sf13!sf-3O1!s^-!s7%!sc$S1KO2p,2raO3g0087S1Lg008RS1M!sO$!u3$Ng008nS1Op,2dsO1O2S1Pg00:XS1QQ!s=+g00;4S1RQ1J!ur'!s%+!u5&SO1S1TO1S1UO1S1VO2S1WO2S1XO2Q1LQ1Mg00;QS1Yg00;og00=QS1Z!tF'1S1[O2S1\Q1QQ1[Q!t:,!xf$]O2S1^O2S1_!wf$>op,3ROMp,3memp,1Sp,1pp,2zp!sx$!w?'!uw$!va$g00@CS1`g00AdS1ap,2HHO<g00CBS1b!suC2spQ1`Q1a!sI'!s+%2dsO<S1cf0Q1cQ!w$$DQg00EXS1d!xO'!s%+1!{T71!s/1!vp,eO1S1fO1S1gO1S1hO1!s$'S1iO1S1j!s8,!s<%k!t@71Q!sO5l!ti:1Q1i!sR1O1S1mg00Fj!v4=O6S1n!vY1g00H9S1og00HVS!s[$dsO1!tE$!~6$qO2S1r!ve/;S1s!v`%J;!wTXg00KJS1t!zr,LjS1u!s5,NHS1v!tX+!z9+?S1w!z`$?g00OfS1xg00PDS1y!sR+!s0'O3S1z!sR%Q!sM$QdS1{!sM+{!sM-|!sJ%Q!ur-p!sE-}O2S1~O2S20O2S21g00SGS22Q1>Q1>Q22!#5$$SaS23Q!#6$%8!wU$24O1S25pB1000S26Q26!vU%TCS27Q1dg00ULS28p,2fxf;Q1AQ1<!y0:!s%+!xq+U!t3%9!xu3!x{&2:Q1EO3S2;!w;+VSS2<O5Q!t@'1!t@71!{O6!t3==!t3&>f0Q2<O5S2?O3!w>$!}_Mf0f0!}W'2@!vA%WdS2Af0f;O2!s7%YCS2B!sm%!#3<0spf1O5S2C!tD$6Q15O1S2D!y;%ZZS2Eg00[:S2Ff0g00\GS2GQ2D!#7@&J!u7&HQ!s=0B!x3$S2I!sE&J!sE1D!s=&K!s=1!sT'L!ss41Q1CO1S2MO1S2N!sM&O!sM42Q1HO1S2PO1S2Q!sM&R!st7!sM$SO1S2T!sM&U!st72Q1eO1S2VO1S2WO1S2X!sU&Y!s|62V!xD%Z!sJ&[!sJ4gO1S2\!sE&]!tg7f!si%^!sJ&_g00\gS2`Q2DO1O3!s$7S2aO2g00]GS2bO3S2c!#<1,f1O2S2dQ1@f=f1O2O3!|_%i201rpB1120g00]gS2eQ2Gg00_4S2f!~/$xO2S2gg00_TS2h!s9%g00`4S2i!z>&!|z2S!{>'jO1S2kO1S2lO2S2mQ2lO4Q2`Q2!ux$nO3S2o!{B%f0O3S2pO2!s$'i211MpB0121O2i221R!s3$2O2f0Q1sQ21!zi$wQ20Q!#3N-!#3$&Q!~{$!}\+?Q!}y'!|p$Q!|p'!|9$Q!|4$?!#=P$!{j%2DQ!v_+!vV%A!vV/!vQ%Q!u#/!tz'!tu/!tl$1LQ1zQ1~!tuGC!tuEC!tuAE!tuV!tl$1LQ1|Q1}!tuGG!tuEG!tuAI!tuV|Q1}g00`QQ1dQ1kQ1lQ1mQ!#<z2Q!#<V/f=O<!#5R$a\!s]/!#6P3dsO8S2q!sR%bmQ1d!sI/2dsO4S2r!sE%d=S2s!#;-'Lg00eZ!sW/p!sW+t!ut$e!ts-3memO3S2u!s_%fiS2v!t8,g00h!~&$w!s_$v!#9l'iAS2xp,1pO1Q1rO3S2y!#;y$jTS2zQ1?Q25!|X+1g00jmS2{Q!#<+$|O3O1Q!sM21O1Q!s@%S2}!~l'31x!wS$3S2~O2S30O2S31O2S32O2S33O2S34O2S35!xM&qQ35!yHGL!yHEL!yHAN!yHU!tl%1LQ2rQ34!tuGP!tuEP!tuARf!vM$6!txR!to$1LQ!yn,33!u#GT!u#ET!u#AV!vvV!ts/1LQ2tQ32!t|GX!t|EX!t|AZ!t|V!tl$1LQ2uQ31!tuG\!tuE\!tuA^!tuV!tl$1LQ2wQ3!#:rG`!tuE`!tuAb!tuV!tl$1LQ2yQ2!#:rGd!tuEd!tuAf!tuVyQ2~fVQ1w!#6f$kOS37!#7J'g00lXS38!#6O&!#VG$g00mfS39g00nES3:!s8$ndS3;Q1xQ!#N$'O2S3<g010<S3=!s@4>O7S3?Q1LQ!t>011TS3@!t>'JQ39!s%$:O1O1S3AQ!t2&u!sp-BQ!t,&!s;/CO7S3D!t,52`S3E!t,-!sx+v!sc-F!sx'!s;/GO7S3H!vD$13l!sz/5=S3I!sz%!#K9%1S!#PW,6S3J!s]%6I!#;D,2zp!sK-4S3K!sK%7X!sH93S3L!sH%92!#RgW!sr-<S3Mg01:E!s7$!w_,!vb,Q!#Rq65S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3T!{NGi!{NEi!{NAk!{NU3?Q3T!x}$DQ3S!tuGm!tuEm!tuAo!tuV!tl$1LQ3HQ3R!tuGq!tuEq!tuAs!tuV!tl$1LQ3JQ3Q!tuGu!tuEu!tuAw!tuV!tl$1LQ3KQ3P!tuGy!tuEy!tuA{!tuV!tl$1LQ3LQ3O!tuG}!tuE}!tu@p+01@!txV!to$1LQ3MQ3N!txFp+01B!t{D!sL$!t~DD!t~VM!#60$;US3U!tR%O1Q1L!#6>-!s7$Q2eg01<j!#6K?!#5`,8!#6W-O3S3V!sk$!#KN%Q!#UH'`O2Q1`O3S3WQ!#JH$XO2S3YO2S3Z!vaMF!vaHF!vaDH!vaR!sO%f0Q!v\-3Z!v_53Y!uBMJ!uBHJ!uBDL!uBZ!u151LQ3VQ3X!u:MN!u:HN!u:DP!wV\!t~$1LQ!yn$!u/MR!u/HR!u/DT!u/\!t~&g01>:g01>US3[!wS'g01@4S3\!s6'f>O3Q!sE0AOS3]!s9-Q!sS-?O3!s5/2Q3NQ!#kZ&Q3<Q1oQ1J!#k{,2S3^O3S3_!sL-B!#lC/3`!sA-F!#l7/3a!sA%g01Ajg01C>!~|-1S3bQ3bO3S3c!sh+g01D]S3dg01E:S3eg01EZS3f!sA%F:!sf/O2S3gO1S3hg01G[!t%1iO2S3jQ3jO3S3k!t-$MQ1YQ!s?%lQ1MQ3hQ3hO2S3mO2S3nO2S3oO2S3pO2S3qO2S3r!yGJY!yGHY!yGD[!#7cU_Q3rQ1LQ3`Q3q!t~J]!t~H]!t~D_!t~V!tu$1LQ3aQ3p!t~Ja!t~Ha!t~Dc!t~V!tu$1LQ3cQ3o!t~Je!t~He!t~Dg!t~V!tu$1LQ3kQ3n!t~Ji!t~Hi!t~D!#K9V!tu$1LQ3lQ3m!t~Jm!t~Hm!t~D!#KBVlQ3mg01I>S3s!#62&x!#SF-Q!#U`2!#TJ&f0Q3>O7i241z!sx$4ftQ3^fEO6!sfHQ3^!sg$Q!tG&B!tG4!#Ui-Af0Q3CO7!t8&q!#7Z+fB!t?3!s^0!sO,!sf$!t<'F!t<4E!t<3G!t<+n!#8U+f?!t<3!#VX0!#~A+3GO7g01IZ!$,uR!#Tt&2HHO<Q1LQ!#8<%`!$1v$2Q1M!sN&!$0S-UO1S3tO1S3uO2S3vO2S3wO2S3x!si-Yp,1SO2S3yQ1MQ3d!#W\$!$+-:2Q2SO1S3z!#}+33{O2S3|Q!t5%}O2S3~!t5'QQ1Y!xc+O2S40!t:%!xw,3^O2S41!sd$O2S42!tp/!x,+O2S43!sa'@!sa04!tG%45O2S46!sd1E!sd,7!sd'!wi+!#>L$!#=i'!tL$8!ss&9O2S4:!ss0!#ml&O2S4;!ss&!#n$-2S4<!sd&=O2S4>!tY1I!sd,?!tY'!s:&Q2lO2S4@!sd&AO2S4B!sd/g01K3S4C!y?$O1!xd$Q3dQ!s8+Q3jO2!va+D!s_/L?S4E!s_-Q!s_$!s8'!#^;%3bO2S4F!sj-GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4!#F\%3xQ4!#ETI25!#53F25!#53B27!#53U!tu$1LQ3~Q4M!t~J9!t~H9!t~D;!t~V!tu$1LQ42Q4L!t~J=!t~H=!t~D?!t~U!tu%1LQ46Q4K!t~JA!t~HA!t~DC!t~V!tu$1LQ4:Q4J!t~JE!t~HE!t~DG!t~V!tu$1LQ4>Q4I!t~JI!t~HI!t~DK!t~V!tu$1LQ4BQ4H!t~JM!t~HM!t~DO!t~V!tu$1LQ4DQ4G!t~JQ!t~HQ!t~DS!t~VDQ4Gg01MJS4Og01N`S4P!$&k/Q3{g01P1S4Qfnp+01bg01QHQ3gO1S4R!#:7&hO2S4Sg01QmS4TQ1JQ3uO2S4U!#=T%1JO2S4V!sU'u!#9;$1YQ3vO!#U,%S4W!s/'X!sN&!s\%Yg01RUS4Zg01S1S4[!t,%f1O3pB0000i252Ha!uM$5S4\Q4YQ4Z!t9'!t-+!v0$5S4]Q!to%1]O2S4^Q!td+!#O6$!t}%^!td,_!s/'`!t#&!tO%1]!tO,!tI'a!tI0!sk,!tI'b!tI'VO2S4c!tI-V!tI,W!tI,d!s/'e!tI1V!tI5f!tI1W!tI3gp,3HM!#>O$!#=k%SUS4hg01TlQ2i!$Me+Q1NO2S4i!#X2-O1S4jO2S4kQ1QQ4j!#DQ&2!s%:;O1O1S4lO1S4m!#Ch%4n!s,%o!s,%pO2S4qO2S4r!|?$kQ4qQ3yf0!s1%f6g01VDS4sg01V^g01WD!y%'O2Q4VeS4tO1S4uQ4df9Q!s3%vQ4_f<!s3&wQ4Wp-0Q1xQ2`g01WeS4xO1g01XQS4yQ!s3&Y1S4zQ1xf1O2S4{g01YOS4|Q1!sE&mS4}g01ZQS4~!s;'[<S50g01[[S51Q51g01\;S52g01\[S53Q!sQ&Q50Q!sG$Q!sB$]?S54!sB;cS55!#Zd$^NS56Q1xQ1YO2S57g01_1S58g01_XS59!sA$3O2S5:O4g01`;S5;O7S5<g01`[S5=!t27f3O6S5>O7S5?Q2{Q51O1Q5<O8g01a?!sX,2O2S5@g01aaf0f2Q4sQ2Eg01bSS5AO2S5BQ1?!s9%c3f0f2O2Q5AO3dg01c_!u,%f1O3O4S5Ci264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!{<$9i2:4__p!s4%:S5D!x<&!{&'f0O2S5E!x#$5F!s:&!s3$G!{c-9!s+$:S5Hf0Q3}p,1SfYO3i2;7__arith!tJ$;i2<7__sat17!s7$<i2=!s7&5!s7$=i2>!s7&3!s7$>i2?2H!}9%?i2@1H!s1$@f1f0O2n20010!s#$12!s/&i2A1a!sb$Ai2B!ss&2!s7$B!sy'C!s=&4!s7$C!tI'D!s=&6!s7$D!tq'E4cstr!s4$EQ4RQ4SQ4UQ4XQ4\Q4]Q4^Q4`Q4aQ!#4&+B!}U$S5IO2S5J!#42+5I!#42+RQ1J!s7$S5K!#4='5L!s/'M!#4=/5I!#4=35N!#4=/!sk,!#4=%5OQ4cQ4eQ4fQ!#4I'!~g/1MQ3|!s^$!~o'Q!~H$Q4vQ5LQ4wQ4_f?!~G%5P!~G/!~5$Q!~=&Q4{Q!~%&Q4}!{|7Q!}c9Q5>Q!}a9Q!}\'d>S5QQ1xQ5:Q!}e%3{O2O3S5RQ!}b$daS5S!sG$!~'%JO2S5TQ10Q3tO1O3S5UO4Q5;O7O7S5V!}J,!tF>Q!t'$Q!s~&TQ1<O3S5W!sn'8Q5@Q5!yJ%!y?%!{2%8!|_%!|W%!|T+f1!#Oi$f0!u1$S5X!#Nx&5Y!s@&1!s@$!x/3!|a&f0Q3y!|^$\O3!|S'F!zf&9!s7$F!zf%!{'%!{H%!|=%!|8C!|3%!|$/!{u/!{j1G!tA&8!s7$G!tG-EO:!#wa$eDS5!zL$3|g01e^S5[Q4PO1O2Q!s>$g01fiS5\!s;$!#Wy$!sT${!#7&%]O2!sQ'!si%h4S5^!si0Q3dQ!s9&!#XO+2WO1S5_O1O1S5`O2S5a!t+&!sy%O2Q4OQ!#BR,!#Ud-Q4Qfop+01_!~8C!|Z@4;!|R54_!|R$WQ5DQ5Hf0Q4=!tH+fJ!x<'!x'~!x'&!wl%g01iB!#]R%3HW!#yx%1M!#`o'!$]4+!#4Q$!$]M+!#]G'9O1S5bO2S5c!vu%!vP@5JQ5MQ5NQ5O!#5n%5bO2!#5c,b!#5c'5c!#5X+!#Bo%!#5U0b!#5U2!#5R0c!#5R0!#5OD4<!#5O:dQ4wQ5LQ5PQ4_fBQ4tO1!#5R+!#5U4g01jWS5eQ1xQ!#@r$!~;$ff1g01k5S5gQ1xO1O4S5h!#5~Z!#?R84O6!#4vA!#69%g01k!#4{$!#@e$!$n1%2S5i!#66&qO2S5jO3O3S5kQ58Q!#66,!#63I!s]%!#5}Ji2H4__x!#M?$H!#630xQ1Lf2!#66'1of1!tp$!#^4'!#67'1of2!sA'!#6>7H!#6D'4;!{9-!}=+QO!#>A$;i2I!#58$21!s7$I!s+$!#6Y5i2J2H!#Ae$J!}`%!}Zl!#6T%i2K!tY&!sg%K!t_-E!s+$@O:Q1L!#5i%4<Q!#6g1Q!#6b%!#d8,!|7$r!#6g%l!#6g,4<Q!#6b25a!s_/!sT%O2g01l6S5m!tG,3|!#7&&!$gn1!$oO4!sA%7O1S5nO1S5o!#hj2!s$,S5p!tX+!#iZ;!$h~-1Q!suAq!#8[/!u2-k!#9L-1kQ!#92$r!#921S5sf1!uu$mIS5tQ5sO1Q!u}/4<Q!u%-5q!v[5!sO,!tB-5r!w+7S5uf!s6$tQ5uO1g01n^!#nHdMQ1Y!$z$'2S5vQ1M!s6'!#QA$5wO2p+02H!$J=$!$A{%!#YRH[!#YRG[!#YRC]!#eRU!$CrRp+02_!t~H_!t~Da!t~V!$C{Rp+02c!t~Hc!t~De!t~V!$D+Rp+02g!t~Hg!t~Di!t~V!$D5Rp+02k!t~Hk!t~Dm!t~V!$D>Rp+02o!t~Ho!t~C31!t~V!$DDU33!t~G33!t~D5!t~VM!t{$!$@a/!u-L7!u-H7!u-D9!u-R!sO%f!$Bin3;!uBH;!uBD=!uBZ!$Bie3?!u:H?!u:DA!wV\!$BiX3C!u/HC!u/DE!u/\!$Bi'204S5x!#?8]Q3Ag021IS5yg0224S5zQ3A!$`K&!s%/AO1S5{O1S5|O1S5}O1S5~O1S60O1S6!#Pt&JQ2IO2S62g022LS63g0231S64Q1xQ5zQ3eQ1Qg023PS65Q3AQ1JQ4s!#[2'66Q61Q2I!s:&!sr%7O<!#T{_62!#T{=!#^<2!#OF%!#OA'!#M;@Tg0242S68!#N7%!u#%9!#MK%!#MI:!t`$!s1$!#V,~!#V,/O4O>!$vl,24YS6:!#N\$g0256S6;Q2g!x|%5RQ1`!y^%2sp!yc1O6S6<Q!%%\&Q1YQ1YO4S6=O4S6>O3g026dS6!%5@$xQ6>O3O3Q1=Q!#F6$!$3D&g027AS6@Q1<f0O2S6A!yV%6AQ41O2O2S6Bf4f1f2!uy%S6CO2i2L2Hx!v8$L!s+$!t#$6BQ2}!|L$L!s+$3Q!{wa5{Q5yQ5zQ5{Q!{=+!#qq$!%<v$6D!xU&EQ63Q!{@1Q65!s^$D!{#&6DO2!{8&!{,eE!{,|6!tz'S6FQ68Q!{$FE!{$~!{$EQ!z{'Q!zv%5{Q6<Q!zD%GO3Q!z?,G!z?2!$9z&!z0/4!z0%Hf6f1Q6C!#6p%!yz/H!yzr|!yz'|!yz,q!ym&I!ym:|Q1q!#6&&qO2S6J!yplI!yp|j!yeJI!ye~!yeV|!ye,K!ye0K!ye2E!ye68!ye%Lf8!ye;L!yer~!ye'~!#4a/eO1S6M!ym&N!ym:~Q6M!#4\&MO2S6O!ymlN!#4_~!t}'P!yxJN!yx~!yxV~!yx,Q!yx0Q!yx2I!yx6@!yx%Rf:!yx;R!yx2g027kQ1`!yw/!#=s3p,2HLO8Q1!$^4$29AS6Sp,1S!yY&TQ1YO3g029a!sqLQ!$Kv'g02;7!s^P!$HK,g02<P!u6PQ6S!$Hw,!u6$U!u6'=i!tVQ!#`h+g02?@!scQ!$Iu,g02@U!u<U!$QS+O2S6V!u<'Al!sqU@!sq0W!sq'CC!sqK5Z!uM'!$Kc-!t-$4F!su$!u]$DX!tjLMQ1J!$OX,g02En!scR@!sc-GD!scK40g02HYQ!$P8+E!{^%J;S6X!#e#+YO2Q1Y!#vW&n!~w'20000S6YO2S6!v3$6!$<+%6[O2S6\g02JX!t'2Q!s~/qO2!#wT+Y!s~3]O2S6^!s~$]!s~&_O2S6`g02L9S6a!#PT%ZQ1KO2S6bO1!t;,6@Q1<Q6bO2S6c!#3>%cQ5KO2O2Q!sa+[!%Mi%2!%c4,2!%c4&S6d!sx6dO2S6e!sx&e!sx4\!%Nc+5nO1S6f!t$,6f!t$+g!t$6gO2S6h!t$&h!t$4]!%Q#/!t'%iO1S6j!t0-j!t0+k!t06kO2S6l!t0&l!t04^!u2-oO1S6m!t$-m!t$+n!t$6nO2S6o!t$&o!t$4_!%S30CO1S6pO1S6q!t0-q!t0+r!t06rO2S6s!t0&s!t04`!x8'N!x8-N!sx+t!sx6tO2S6!$DC%6u!sx4a!sx'Q!sx-Q!sx+v!sx6vO2S6w!sx&w!sx4b!sx'T!sx-T!sx+x!sx6xO2S6y!sx&y!sx4c!sx'X!sx-X!sx+z!sx6zO2S6{!sx&{!sx4d!sx'Z!sx-Z!sx+|!sx6|O2S6}!sx&}!sx4e!sx'\!sx-\!sx+~!sx6~O2S70!sx%70!sx4f!sx'^!sx-^!sx'71!sx571O2S72!sx&!#|I$O2g02ME!#EG3dsp+03KO5g02N_S73!$dS,!$bH$2XO2S74Q61!$F?+!sU$Og!st:LO5Q!so6!#x]'!{s$75O1O1S76O2S77Q5|!$G3,5g02Q:!t+:M!t+:YO2S78Q61!#?,+5!$g_%78!s+$!s[,f0!sN1pB0124f0p,1Sg02RKS79p!%r\$6!s^/!t8$!s`0g02R!%>b+Q!%>]=p+02fO7!u22!#@B17:!v$$[!t#$T>!#:^%!$1g24mO1S7;!${i/7<!sC$!%i&+!w4$4oO1S7=O1S7>O2S7?!xv$USS7@!#a|_:!$m#'!#KP$!s7,!z4%!#<-+O2S7A!#KR83:Q1Y!#RA&!x,$B!s}+!#;o&!sD&!sr,C!#Kl&g02VhS7D!#@s17EQ43Q4Y!{x'!$Ne-000S7FQ7D!w<3GQ!$fk$1Y!s7&H!se'U!se3IQ7Dp!#GJ'7JQ3yQ!sU,T!sU3K!$5vH!#Mo+!tl$!#D0/7LQ47!uH-V!t23M!#NK57A!$OM'7!$CJ$7NQ4df:!s3&OQ5Lf=!s3&PQ4_f@!s3&Q!#Nmd7Q!#dP'!x$-R!#NrB7A!#Nr&i2M!$/j$3!sH%Mi2N!s7&!$1g$Ni2O!s7&!$IR$Oi2P!s7&!sj%Pi2Q2H!#M@$Q!s+$J!#ORBi2R!$10%!$@u$Ri2S!s7&!$BI$S!t$'T!t9&!$33$T!tP'U!s=&!$=r$U!tx'V!s=&!$LR$V!uH'W!s=&!uu%Wi2X!s7&!tL%Xi2Y!s7&!tL%Y!s+$EO4!}&'!$w9&9Q61O1S7SO!#Ua'3O1Q6fO2S7T!}2:!|v27CQ7SQ6f!#Uq&!sb$U!#Uh'7EQ7FQ7GQ7IQ7JQ!{=WLQ!zg9T!#V4'!z`$Q!zY$Q!zR$Q!zKf7R!zK,!uL%V!zFDT!#V:/M!x6%!xS%!s+$P!ylO!s+$R!s+$!yV&!s+$T!sv-U!t0-V!tB-W!s+$X!s+$!xl+O@g02WYS7W!#VZ%3:g02Xf!#l3?7X!#V{$7Y!s['!xn&!s?&O2Q!#8`c!#],'!s2$!#8V'6MO2S7Z!#8Q>7B!#]-%6O!z0~!z0+Z!z0~!#5U'6P!y}DZ!y}~!y}d!#bA+!#3^&6M!|O&[!#b9>6O!#3O%!#3D~!#3D+[!x:~1xQ!#bM$!#39E[!#39~!#39dQ7WQ!~Z+5~!~U,g02Z?S7\Q!$h\0g02ZaS7]Q1Q!s@2S7^!#E?04iO2S7_g02[ES7`!sU4aO3Q7aQ2EQ7]Q7^Q7_!$&VH4!%#kG4!%#kC4!%#kS1Q7^g02[bS7bQ2EQ2!s+$!#^3%h!#Zx$f0!uy0!#Zl0!v4%3i2Z1b!s|$ZQ7b!ye$S!v=$^O2S7cQ1x!s{%f0!sU$!#KK$S7d!sS&4iQ7d!#<~%4iO2Q7cg02\@S7e!sl%!|l~!|l%!#Pf'!tM$!xy&^O2O2S7f!}/D!$abo!#m5D1NO2S7gQ58Q5:!}f&S7h!saB:Q6!$`z-0!&4o$3S7i!si+jO7S7k!$Re+!tpW7Q58g02\cS7l!tF&7gO3S7m!#3`'!#@S?m!tu4:!tu%n!$TV'!$SyBS7o!vE$!xB%Nf0O2S7pQ1Qf0Q1WO2S7qO2S7r!xd,2if!$tY%7!#\y%7s!xn&!|[-9S7tf0!#Ur+p+04EO!#Hd$!#5d~!#5dZ3O6Q4hQ4iO1S7ug02]FS7v!s6&wO6Q7`!#543xQ3]Q1?Q2EQ7xQ2bO3S7yQ1M!#5C3z!v7%Q7zQ7y!s2%g02^a!sx2!#;^~!#;^$z!}UG!}X6!$]<E!zgF!|K,{!$\,H7m!}n$!s^,|!$k/GH!u<&1QQ2if0!zk&}f!wR$~Q1MQ7sf!zm2!s+$H!#7f/!zz+fG!$en/!#=]~!#=]V6!#9{&jQ4iO3S80eQ80g02_AS81g02_bS82g02a0S8!#\U+g02b<S84p+044g02cF!xh$GQ1x!#Wp$G!s6$m!s9'!#no%!s4$g02ccS85Q1]Q1[O2S86!sV&4j!s/&6Y!s/']!s/&!%$w+!s6&y!s61!#Yt+!sE%[Q2`!y0$!&<w987g02e1S88O3S89g02f>S8:!%t}-!%ts&g02gPS8;!s5,i6S8<!}Y'4S8=g02j\S8>O4S8?O3S8@g02kfS8AQ2bg02m4S8Bg02mfS8C!$@i6!s%U7SO1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8!sv$TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[g02o4S8\Q1Y!uu%!wj$82Q!ud&30BS8^g0314S8_Q6DQ8!xT$`Q!sZ-a!sZ%g032BS8bg033PS8cQ8[!#`w&!$q@$M!$_[%8dO3S8eQ8cQ!v`%!t[%fO1S8gQ1YQ2lO3S8hO2S8i!t&+4\S8jQ8[Q2XQ61Q!wB8!sj%k!t4%lO1S8mO1S8nO1S8oO1S8pO4S8q!uZ'!su$76Q5|!tW'!sK$rO1S8sO4S8t!v+,5Ag035jS8uQ8_Q5Ig036\S8vQ8pQ8\g037jS8w!&XF$8xO1O2S8yO2S8zQ!sr%{!tD01Y!u;,!t?%|O1S8}O4S8~!wJ/Q8BQ8}!w5-90!sE1^Q!w_&}O2S91!sP/2!sP'b!w2$}Q2IQ1BQ2VO1S93O3S94Q!w,$95!tk-!sM$!v1,|O1S96O1S97O4S98Q2`Q82O1O3S99O3S9:O3S9;O3S9<O3S9=O3S9>O3S9?O3S9@O3S9AO3S9B!#:u~kQ4q!&<`%!#4e%1YO3O1!#E]y!#cfE!#E;&!#;$&g038H!stV:g038lS9CQ57!#;F&9DO6!#CWC9E!#;B%!%0v$!#Jk%1!v7$S9Fg039S!#gP-!#C5%9G!#oO$fm!#C+~!#C+`!xX+g03:0S9HQ8?!#4H$9IQ!s4&!{m&2S9JO3O1eQ!#;9,!sG$]O4eS9KQ81!{`$@Q8aQ9AfW!#<4%!sm&`O2Q9JO3!sf5a!sf$L!sf-iQ9@!#N\%2m!x'$!$mW%!zO$8dO2S9M!wR%!%V6$m!%UJ$9NQ78!#Pz'4!si%!{'%!sj'9MQ2m!s_%9Nf0!sS-!|cpQ!#C}Yg03;:S9O!{FVQQ1xQ!#Le%i!#m,,!#9&$k!#9&%9PO2S9QO3S9RQ9QO3!#O/09S!t4BRQ58Q9!#mz&!$zU,!u&]!%3<'8dO2O3S9TQ58!u@3!xN%UO3S9V!#O2G!t&%9VQ!s[%W!u^0!%3#I!#Fv&!$tn'2if1Q!va%X!s-&!%<j$9!$st$XQ9XO!$uV,df1!zm&[Q2if2!u=&\!zx+9\!s9&!$qM$!#Gh7!#h9&SfD!#G]&i2[!#nr$8!#p%$[i2\!s7&!#3r$\i2]!s7&!sY%]i2^!s7&!#r9$^i2_!s7&!#p?$_i2`!s7&!v-%`i2a!s7&!v9%ai2b!s7&!#pJ$bi2c!s7&!#pJ$ci2d!s7%9!#4^$di2e!s7&!tx%ei2f!s7&!tx%!%AG$EQ78Q!#~K,!~3%1YO2S9^Q79Q2mO1S9_O6!wS,9I!vz$!s1$!#3j$gO2S9`!s]&a!w',`!w'&b!s]&1Y!#]%$!#4:4iO4eS9c!#4:,qQ9?g03;^S9d!sR,!$'/1!#LI,<!#4g%!sB-!#\n%!sK-0!#\u&!#\J~!#\J$!tH1!$,2,3!#=ia!#[7B9C!#=R,!#<PAe!vC+f0!v;%!#<1$f!#X@-O1S9g!s^$!#<8~!#<8Z6S!w+/!%73$oQ2IQ3e!#y-$9hO2S9iO2S9jO2Q7e!sV-9jQ5y!#[X+!&x6-9kQ1Q!sQ0O2S9l!#ee$!sC3!tF/2IO2S9mO2S9nO2S9oO2S9pg03<nS9qQ9kQ9l!s+$og03=WS9r!s4$kQ4sp-0Q9kO2O3Q63Q!#UR'1xf!%7~$3!s4%!#>v$>=S9sQ1Q!w6%O1i2g1y!sM$g!sS%S9t!z?7!$,J&!ub,Q9jQ9ng03>[S9u!tF'!s%/R!tR0!s19R!sS&!t,$g03?AS9v!t|+?dS9wQ1R!t|&4O2i2h1m!sc$hi2i1n!s1$iS9x!vi$JQ66Q9iQ9mQ!ta9o!taFo!ta/Q!t\'Q9wQ1o!tW,!tR%!tM'y!x2%Q67Q9hQ2Ig03@HS9z!#rp%!s%%3eQ3e!tD:64!t>&3ef0O!#k?&3S9{!$VH,S9|OBOBS9}O<O6!#A:q!%?5$!zA%~!%?8+9m!#zS'9n!#;9&S:!$06&:1!%?;/9m!%Mj3:2!%?>/!sk,pB1!sF$3!#5_59p!$XE-:0Q7OQ4dQ7PQ5LQ7QQ4_fC!$0i$:4!#L>[!#i6E<!#jHG!%=7'7S:5!#@:BQ1xQ!#gw$5G!}?$!$?1%S:6!#?6-!#gd2IO2S:!so%;!#5#,!#6U4S!t5$!#6U~!#6U5i2j!#>f$4!t#%ji2k!s7&!#?0$k!s+$EO4O3O6O8Q22Q4y!&g_$:8Q:8Q1LQ1?Q23Q:8O1S:9g03@mS::!#=\+1G!#>{&4!#u`$89Q8=Q8>O4S:;!#Lw$:<Q2XO2O1Q61O4g03B3S:=Q:8f0O2S:>O3!#MX'BUS:?f0O1Q9HQ:;Q8pO2O3O2i2l2bs!v]$l!#?[6qO4eS:@!#?[,tQ9>Q!#?V/!$BY0!s0,f;!#?V&y!#?V4y!#?V~!#?V9!#j0D9eQ!#=o$!#l@'!x?%!#=l;S:A!z@~!z@<!s+$!#=o$y!#=o95|O1S:BO2S:CO2S:D!#=o%!sV+:D!#=o0!#o',:EQ1Q!sQ0O2S:!$Do%!sC3!tF/1qO2S:GO2S:HO2S:!}~$JQ9qQ:EQ:F!s+$IQ9r!s/$E!#=e%:E!#=eA9t!yu7!#=;&!u-,Q:DQ:HQ!#=6^!#<I-:CQ:G!#<I_!#;p-:BQ1qQ!#;kM9{!$qx%6JO<OBOBS:K!#;PW!#;2$!w\%L!#;2+:G!#;2':H!#;2+M!s/'N!#;2/:G!#;24O!#;2/!sk,!#;2&P!}YT:J!}Y;:M!#;P$Q!#;I]!$#@\7;O2!#W40:Q!#;sC5!$>s&7>O2!s^+R!%Rn-!#<w^!#~7'S:SO7S:T!#<zF!~M%7;!#8p$UQ1Mf0!tn$S:V!~=%!#=>&!$'l%:W!#=>2!#7`'Q!#as&S:X!#4K,!#Lj~!#LjRj!s+$!#<}5!#<u-:9Q!#<h4:<Q76O2O1Q5|O4Q!#<;+Q!#<60s!#<6$!uR$!#<07tO4eS:Y!#<0,{Q9=!#;`%3d!#K;,8xO2S:Z!wm$Q!#9{/!#a>w!#;h6QQ:Z!tF/!$#%{!#~TJ!#_m2!vA$[O3S:\!$#M/!#^rO7~Q1Q!#^@%!sw$]!#~`OH!#~`~!#~``Q6SQ:ZQ5KO2S:^Q7e!s4%!$85~!$850:Z!#9K$!tS&!yXI!#L;w!$6KCQ:\!#f+G!z$&W!#evKQ!#Lb'!v2&!&-1%:]!v2&!#Lh>F!#qH~!#qH`O3S:_O6!uA$^!#3+-eQ1Q!#cn&zO2S:`!s4'sO2S:a!#5m6{O4e!#5j,~Q9<!#oz0!#7KBf1!#Lf%!#7B5!$e3'!#7@,!#6A%!#L$,!$ea2!s/+f9!#7E&!s@'1!#K~&!sI+!#dU~!#dU6!ts4!#dSE!#L<&!sY+!#L;A!#4f~!#4fD!uX+!#bb&!s7-!#Kp%4?Q1Q!sO1S:b!#@F$!sB3nO2S:cO2S:dQ9qQ4?Q:b!s+$cQ9rQ4?!s%$sp-0Q4?!#KFD!wE4!#]W&!vy'!#aX%Q!#]Dw9~Q:1Q:2Q!#\,7:d!#\,B!#G[v<!#=OI9UO3S:e!%rq/S:f!#G+,!#\4H1LQ5E!#th%0!#pC$:g!&Rf$:hO2Q!#\?3!wa'p+0!%R&$!#\;~!#\;\!s+$!#E~8!#s~0!#F4I1Y!#[X'!#F4<}O2S:i!#F7@~!#7H/90Q9;!$1T~!$1T/!#6x,!$1YH9EQ9G!xc-flO!$-X~!$-Xh!#;l&!wT$jQ!$-C990!wO12Q9:fT!sh091!$-@:92!sc15Q99!$-=7!#68,3O2S:kf!$-B%9NQ7:!$,b~!$,bV!$'Y:!$+RB!#46$!$+Ry93O2O3S:l!t2$!$+9H!$+'%!so'69O3S:m!$+9[!$'r$:g!$'r5!xE%nQ!$'h&9]!s>%2IO2S:o!$'h?!|e,C!#Lj/[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!&A@$b!s+$c!s+$d!s+$e!s+$!$&A&9^Q!$%x0:j!u$$Q!$%b&!$%W$:j!t~$!$%W795!{Q1!$?l'!#h|0!%%U%Q1[f8!#hn&[Q!#Cg'1[!$%8~!$%88[Q1[!#CUM1[!#CO~!#COd1[Q!#h<'[!#h5,!'vW&!#gt$p!#C=$!s<,HO2S:qO2S:rQ9qQ1\Q:p!s+$qQ9r!sN$\!#C7%1\!#gWE[Q1[!#gI&[!#gB'!#dqY:LQ:NQ:OQ!#cZVr!#cZ~:T!#A~+T!#A~MQf0!$gl$:sO2Q!#`t4[p+04H!#AmG!#`m~!#`m{i!#3O$!#`mA97!#`mA98O4eg03CR!#3}$O2O6!s$'S:t!s3,O6g03D3S:u!sf0!$Mi%]Q9BO3O4S:veQ:vg03E@S:w!sB$!t?-:;O3S:x!s\&98!s/'!$NY&!$O4'!$Og+!$P7'!$Pj'!$Qg'!$RB'!$SG%Q!$TT&Q8]!$O$+!$Y9':y!$YH/:zf0O4Q!uF/:;Q:zO4S:{eQ:{g03FTS:!'y|$=!$pX%6Q2KO2S:}Q!+-[-L!sJ3LO2S:~!+-=1S;0!sQ6HO2S;1Q1GQ9NO1S;2O3S;3Q4ZO2S;4O2!#|+$:|Q;0Q;!$]W$!s4$3Q4!$pb$=!+-a+!s3$?Q1=f0Q;2!#8U%Zg03FoS;5!|L$=Q1G!sW'Q9N!#3h&=!|N%Q1GO2S;6!#90~!#90+!tS'O3S;7!$;9~!$;9%!$HU-!#O?%;8!s-&9!$;UG!#<V'f0!$EJ%!#O1%;:!s-&;!$;h&!#?a%!#;1~!#;1a;7eO8Q;1p+043O6Q1EO4O4O4!zc,!{M$!$'K+6!$'K-;<Q8[O2!{g1!{Z$Q9HQ;<Q8CQ8kO1S;=!sL3!{U&!sL%vQ8gQ8\Q2lO1O2S;>!sT&4Z!#A^$S;?eQ;?eg03GLQ;<!|E&GQ2!'>M$3HZS;@O2S;A!%vd%;@Q1DQ8[O4Q2GQ!s=0IQ;=!s=6JQ;>!'y<$;A!#3:&S;BO3S;CeS;DQ;CQ:|Q1LQ3yQ1Qp!'+m6!s%~!s%K7=O1S;EO1!s$?S;FO1S;G!sLA!s$CS;HO1S;IO2S;!'KF%!#gV'2mO2S;KQ1QQ2mQ!sJ%LO2S;M!sM&5v!vc$!$k'%6MO2S;NO2S;OQ1L!#3,%6\!s+$!'E+$!$B+5BQ!u>%PO2S;QO2S;R!sQ&!$'f2!sI%SO2S;T!sI&!#_R1!tq%UO2S;V!u@'!+;L'BQ;GO1S;WO2S;XO2S;Y!#7C%!s'$[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2Q:|Q3yQ;J!#6R~kQ!&nV/!#6B;!&Y?&!&h0$p+02F!#rk~!#rka!vO~!vO$;J!vOC!&f/\!&dXJ:!%B:+!zE%b!#bB&;c!&dXO5Y!$%-$!sl%d!#Rj3!&d7+!xec1!$x4~2EO!#@n$MQ;a!s/$KQ;L!xy~!xy&K!xy}!#x/U9Q!$0|0;eQ5>O7S;f!ymJ7Q58Q;8!sf+g!ybIS;h!&tm/9Pf0O2S;if1O2S;jQ!%/=,!#@~$kO2S;l!z+5S;mf0Q3w!$^`$+02J!#3o~!#3o~!#3ofL!yt~!yt9>!$7EG!#o7';nO7S;o!ytI;8Q68Q!#4X'!&r/Vf0!#oa$;pO2S;qQ1QQ;kQ;I!#`S5:f0!zI%!#Gv$2S;r!ykh!#4u~!#4u+OQ;`Q:|Q5vQ;N!z#~!z#%5v!#>AK5w!%QE'+01h!}T~!}T~!}TiN!}T~!}T^7g!}T+s!&m[K:!%S@/!}QZ1NO2S;tO2!#?9$6M!}M:5v!yZ~!yZo!}C%4rQ;_!s/$!x[$!yn~!yn$4k!ynF!s%+Q1!$My0!#sZ3e!xN$!s+4!&v1$4O2f5!%TG&O4!s23!sV45!sV=O4f!t<2!s@%f5Q5f!su/!s=+!sy%3O2!#V>$S;u!{~D<!{5+!$Krn7Q58!&wJ%6i!$K:'!&xM:7O6O7S;v!tY~!tY$19!tYD8!tY%w!tY~!tY%T!tYD9!tY%x!tY~!tY%f!tYD:!tY%y!#5Q+<O8!s$'!#yOFi2m4__x!#d6$mi2n4__x4!s4$ni2o4__x!%zW$o!#5_$i2p4__p!#jM$pi2q4__p!sd%qi2r4__p!sd%r!}p?5E!#Gd%1Yf5O2S;zf6O2S;{Q1LQ;zf8O2S;|!s3&:O2S;}!s3&<O2S;~Q;z!#6l'!s+;!#{$'!s+$m!s+$n!s+$o!#7D$!s+$p!s+$q!s+$rf0Q3}Q45Q49Q4A!$7x,!%v%&!%xT&p,1SQ4jf6p+022p+02:p+02>!#PF$!&Bb$!#>f~!#>f~!#>f^4q!#7vn!#5{E!#V7J4p!$YV+<0!}oC!#5GD!#46D!~}E!}l-<0!}lQ!}d%!}\%!}T/!}L%!}D%!}<E1Qf0!v8$Q;{Q;|Q;}Q;~Q1Qf5!s<$!|p~!|pM5!|p~!|pv!#A|$6\Q;^!s/$ZQ6[!}+~!}+%6Z!#LAK6[Q6Yfe!#L9~!#L9~!#L9e6[!#L9~!#L9Y68Q5T!#4N'1!#L9,<1!#],I<2!#Kj/Qf0!'Xr&!$f&$J!#Kg6S<3f0!zd$!y'~!y'e!|d&`Q;]!s/$^Q6_!y?~!y?&^!|dM_Q6]fd!|d~!|d~!|di_!vKD<2Q!z+%^!vK~!vKg!#],%RQ;\Q:|Q9kQ;Q!v_~!v_%9k!#4E~!#4E67hQ5>!#Y'-<!#XYQQ7p!'>F$G!#bo8X!%1#2!#^~~!#^~~!#^~eQ!#9k~!#9k97j!#^QP!#va%P!#GP,4!#^\T7q!#9i&;PO2S<5!y39P!y3m!#ht~!#ht+TQ;[Q:|Q:EQ;S!yG~!yG%:E!yG~!yG8:Q!~mc:U!~m?7?!$~V/!~j~!~j~!~jhS!~j~!~j;!%,&/!~5W:VO2Q!~':7<!xIj!~$~!~$-VQ;ZQ:|Q4?Q;U!#Xa~!#Xa$?!#DuK!#Ro,!$h`$!|3~!|3~!|3hU!|3~!|3<fO7S<6!|6+!$2}Q!|6%hO2S<7Q!$2}94?!xQl!|;~!|;-YQ4!|;$1\Q;X!xe~!xe%1\!|;L1_!$W$'!|5~!|5~!|5hX!|5~!|5<S!#E-WW!#E-'!|dVs!#E''W!$-~:\!x~f!|b~!|b&!$Oh&!s$1Q!$IS,g03IhS<8!$Ox%7!$Ox-<9Q8ZO2S<:!%2N$<:Q;I!#['$!$J<,<8Q<9Q8fO2S<;!sO&;!sO>kO2S<<!sO&<Q6M!sO;lO2S<=!sO&=!#js$!sO8mO2S<>!sO&>!#\w'!sO5nO2S<?!sO&?!sO>oO2S<@!sO&@!#Kl$!sO8rO2S<!'3]%<A!sO>|O2S<B!sO&B!v==96O2S<C!sO&C!{/%2!$SC'!s$1S<DeQ<Deg03K2Q<9!$SL%64Q1xO2S<EQ2h!%N]%8ZQ;IO4S<FQ2GQ!s@0f!s@&G!s@4kQ6MO4S<H!s@4lQ4pO4S<I!s@4mQ1JO4S<J!s@4n!s@&K!s@4oQ;PO4S<L!s@4r!s@&M!s@4|!u+&N!s@396Q;WO4S<OQ2`Q<EO1S<PO!&<26<QO2S<ReS<SQ<RQ:|!~`%!wV&!&<;8Q!&<6'Q!&<1'Q3:f0O6S<T!w}&TQ1BQ4lO1S<U!wn%VpB112!$Y%$!t2Z!+bL&O6S<W!t7&WQ1BQ;!uY$X!t7%Y!t7%S<Z!t:_A!t5%[!t5&[Q!t,'\!t,']!t,^5{!t,%^!t,&^!t,+_!t,'`!$TA$<aO2S<bO2!$[`$LA!t2,f0O2Q<VepB0123Q:|Q<ZQ<b!sO%M_S<c!tT,!sR%Y!sR/]Q<aQ1xQ<c!tq,!sM%\!sM/`Q4Z!sM'<!sM0_!sM'!#6b+!v12g03O=S<d!#6Y%9!#6Y/e!yK%3S<f!u|&fQ!yC%!y@9<dQ<e!xs-3S<g!s_&g!v]&!s_@A!sZ%!'2|%<h!sZF!wm$3S<!&X7%<i!sZ1!#4A+S<jeQ<jeg03P!$b9&8!ud-!}X33:Q<U!s=6!&kF%<X!sB6A!s=85{!s=%!~?-2S<keS<lQ<kQ:|g03QWS<!,Sq+Q<eQ2hg03ReS<nQ2EQ8hQ2bO4S<oO4S<pQ1LQ!sV4Q!sQ&e!sQ&qO4S<r!sQ?94!sQ&sO4S<t!s|@cQ8g!$b]&hO1O1S<u!&D>$<vQ5AO4S<wO4S<x!slE5`Q<uO3S<y!s_&zO4S<{!tML2Q2P!$aG%<|Q5`O3S<}!sq&~O4S=0!sqE76Q<|O3S=1!s_%=2O4S=3!tRN6!,p@%S=4Q76O3S=5!sq&6O4S=7!u~FIQ=4O3S=8!s_&9O4S=:!tRH2jO1S=;Q5IO3S=<!sg&=O4S=>!sgH5_O1S=?Q=;O3S=@!sg&!s'$B!sgH75O1S=CQ=?O3S=D!sg&EO4S=F!sgF]Q=CO3S=G!s_&HO4S=I!s_E2XQ1]O3S=J!s_&KO4S=L!w4FbQ2XO3S=M!s_&NO4S=O!t@FIQ5bO3S=P!s_&QO4S=R!uZFYQ2!we$S!s_&TO4S=U!#9+$=VO2S=WO2S=XO2S=YO2S=!s?$[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2!%9P/!%C7'9N!%W7$=e!%9;'!$]n$=e!#NB~!#NB$!$]nCQ;hQ!$ZJ2LO3S=!%4I$!#Qo~!#QoYS=g!vV~!vV%=e!#Qr{!$Y\K9Q!+=f-S=h!#QQO;!+Pn$dQ;kQ2lO!'?j$S=i!#QV7!$YI,!xj$!%,o$!#{E~!#{E\!%;q&!#?e'!%~f$<e!&>c$=k!&>c$=lO2S=m!u{&=!u{0nO2eg03T1S=o!s_$hO2eQ2Ep-0Q6?!#3@%<oO3g03U<S=p!#3b/6:!sH-S=qO4Q!sm%=qO2!&tu,101eQ<peQ:|Q<rQ=d!%[#0!~~,M!te&r!~~/3yQ=r!{N~!{N%!$s:W!#]k~!#]k~!#]kf=r!#]k|!$s:I!&M[$!+X^X!+XB$9[!z0$!~i8!$s&+H!$/+~!$/+c!%Us0!~k6[O2S=s!&J/%!~e's!&Jv$!%hV$e!}n&8e!~]7qO3Q!~X<qO3S=t!~X,t!~X6r!~X%tQ=cQ:|!tn&7:O2S=uQ1MQ:k!~V&v!zt~!zt&u!zt}?!#eEI!%n2$m!ztX!+in%Q:o!zt:!#tL14!#4P~!#4P~!#4Pfv!xZ|!#t,,!xZ@!%UY$!#4PX<7!|&$n!#4P<!#tU14!#4U~!#4Uc!#4G5}O2S=w!%Tw%!#4G&w!%UE$!#4G094!#4G6s!#4G>sO3S=x!#4G+x!#4G5t!#4G$xQ=bQ!%:5$!tq+2mQ<uO2S=yO2S=zQ=eO2S={!sJ&!#Vf$2S=|Q!+ut%3VFS=}!tZ,1GQ=yO1S=~!%eX$5AO3S>0!''6~!''6%={!#@XC!#sqn;eQ;nO7S>1!{y,!$d@\QQ!$|E$!#t<$!wH$>2O3S>3!#It&>4Q=h!%|jH1LQ;iQ;pO2S>5!xL0;k!t&&6O2S>7Q=i!|q1!&bo&+02LO2S>!&aA$!#tZ~!#tZYQ:|Q=|Q>0!ym~!ym&|!ymD!$q`3!'F]N>2Q58Q9!%&g&!xL;!tV$!s1$!#5=~!#5=Yg03WFS>9!~e,=yQ61!wb~!wb&z!#TS|!%6#+>!$9GIS>!#T%'jQ>7!$W65>;Q!#YL~!#YL`!$/e~!$/e$!#;/$y!%k8$>!+r^$S>=!#Y_~!#Y_G!#6|$>3!%n<$>>!#@JUS>?!#Ym2>6!u_$!#@U9S>@Q!#Y\]!#6]~12EQ5yg03X[S>A!#pu'!+:E$!+zL+!x4%B!'W/+>AQ3eQ1Mg03Y!'cd7!+:C3!z&}>B!#7\~xQ7RQ5!+:bF>B!#7\~!#7\`O4S>C!+:U+=y!+:O-!}`%9hO2S>DO2!+nZ$[f1g03YWS>E!s[-@Q1<f1O2S>FO2S>GQ1QQ>FQ>DO2S>H!$-4$!s<,<O2O2S>IQ9qQ>GQ>H!sB,!tB%!%o0,2IO1S>JO2S>KO2Q9sQ>GO1!%o^@>FQ>F!%bt%!t_%LQ>DQ>K!&W/83d!&W/D!sJ$Q!&lR73d!wz%!&lR3>!v:$=y!sZ&=yO2Q9hQ>JQ9|OBO<O6f0O4Q>I!#6u~!#6u$!wo$!-%\&9PO2S>N!w|&AO2S>O!xc%>OQ3dQ>N!sI$!wk%P!#GxF!#7A5!,&F\!#A`?!'-N$!&Kx&!#7zAiQ68Q>>!#7l&7!#Ht_!%fr+QO3S>Q!tWT!#9Y%Q!sg$!tb+S>R!${XH!w-&!x9%3dQ;:!#I>%Sf!'~+$f1!x'$!'{Y%>TO!$8<&MQ9Xf!$p6%2Q9Y!xG%U!${+4f0!y&&IO2!yA$fGO3S>!#3J$!#:A~!#:AYi2s3Hx!t%%s!}3&!+Gu%O8!$?\2!#lp%!vR%WO2Q=n!v>%!#R#&Q!#Qz1>WO1g03Z>S>XQ2iQ2l!sc$O!#R1&!#TS%!#T30<vO4!#T\4w!#T\>wO3S>Y!#T\'>Y!#T\5x!#T\${Q=a!#T\55`O2S>ZO2S>[!#78%!&s$%>\!sR&!$'k$2S>]!uc:ZO1S>^!#T_-_!#T_~!#T_%>\!#T_x!#T@v!w+%`O3S>a!#T@'b!#4^G!&RVP!#T_4!tI%cO2S>dQ1MQ>6!&Rd5Q!#TY~!#TYd>]Q>!$zr~!$zr$>]!#TY~xQ>`Q58Q>2!#C{C]!#C{~!#C{`Q!#TT->Z!#TT~!#TT&>[!#TT~!#TT'b!#NhJe!#TT,!$]^5S>f!#TT~!#TT~!#TTl>Z!#?0%g!#TT%h!#TT~!#TTNa!#TT%i!#TTWj!#TT3c!#TT@k!#TT~!#TTb!#N}->Z!#N}1>Z!#N}%l!#N},Q!#Nx'>Z!#M5%m!#NX&lO2S>!#AN%!s<,g!#?2$oQ9qQ>mQ>n!sB,!t3%!#N^$p!#N^%m!#N^H>LQ>lQ>p!#NS_>!u<%Z!#OT&Z!#Mz9o!#59~!#59$!#M@~!#M@Ua!#M@Ti!#M@4!#Kd]!#@C$q!#Kd0!+v,%>rO2O2Q!#KK6Q!#K6~!#K6`!s+$!#K/J!uu%s!#^o$>W!#C7%!|g$!#HR:sO1Q!#K2$<u!sf$!#K2Ay!#K26z!#K2>zO3S>!$-1+>!$-16{eQ:|Q=0Q=`!#xh6|O2S>uO2S>v!#3J%!#K2&!/<,$MQ!$O+$2S>x!u^:uO1S>y!#K2-z!#K2~!#K2&w!#K2~!#K2p!w+%{O3S>|!#K2'}!~PH!#K2b!tI%~O2S?0!xO$c!#K2~!#K2yxQ>z!yg~!yg&x!#K2~xQ>{Q58Q>`!#K2Cx!#K2~!#K2nu!#K2~!#K2'v!#K2~!#K2'}!#EFI?1!#K2+?0!#E65?2!#K2~!#K2~!#K2mu!#>V$?3!#K2$?4!#K2~!#K2N|!#K2$?5!#K2V?6!#K23~!#K2??7!#K2~!#K2ou!#K22u!#K2$?8!#K28u!#K2$?9!#JX%?8O2S?:!#AI$!s<,3O2O2S?;Q9qQ?9Q?:!sB,!t3%>JO2S?<!#K2$?9!#K2K?8Q?<!#K2cuQ>u!#K2&u!#K28?;!#K2~!#K2~!#K2[|!#K2S?5!#K2o<|O2S?=!#K2/?=!#3Z%>!#K2~!#K2~!#K2K!uu%?!#K2%s!#K2-!#HR9??!#K2'5`!sf$!#K2A}!#K26~!#K2>~O3S?@!#K2'?@!#K24=0!#K2$3Q=_!#K2576O2S?AO2S?B!#3J%!#K2%?C!sR&!$rW$2S?D!u^:AO1S?E!#K2,?F!#K2~!#K2%?C!#K2~!#K2p!w+%GO3S?H!#K2&?I!~PH!#K2b!tI%JO2S?K!xO$~!#K2~!#K2x?DQ?F!yg~!yg&D!#K2~xQ?GQ58Q>{!#K2B?D!#K2~!#K2m?A!#K2~!#K2&?B!#K2~!#K2&?I!#EFJL!#K2,K!#E66M!#K2~!#K2~!#K2l?A!#>V%!$|A%?O!#K2~!#K2M?H!#K2%P!#K2WQ!#K22?J!#K2@R!#K2~!#K2n?A!#K21?A!#K2%S!#K27?A!#K2%T!#Jt&SO2S?U!#K2%!s<+N!#?2$VQ9qQ?TQ?U!sB,!t3%!#K2$W!#K2%T!#K2LSQ?W!#K2b?AQ?A!#K2%?A!#K29V!#K2~!#K2~!#K2Z?H!#K2TP!#K2o!#@C$X!#K20X!#3Z%Y!#K2~!#K2~!#K2K!uu%Z!#K2$??!#K2,!#HR;Z!#o>+|!'l@%!#K2>=1!#K25=2!#K2==2O3S?[!#K2+[!#K253!#K2$7Q=^!#K25=4O2S?\O2S?]!#3J%!#K2&^!sR&!%=p$2S?_!u^:\O1S?`!#K2-a!#K2~!#K2&^!#K2~!#K2p!w+%bO3S?c!#K2'd!~PH!#K2b!tI%eO2S?f!xO$J!#K2~!#K2y_Q?a!yg~!yg&_!#K2~xQ?bQ58Q?G!#K2C_!#K2~!#K2n\!#K2~!#K2']!#K2~!#K2'd!#EFJg!#K2,f!#E66h!#K2~!#K2~!#K2m\!#>V%i!#K2%j!#K2~!#K2Nc!#K2%k!#K2Wl!#K23e!#K2@m!#K2~!#K2o\!#K22\!#K2%n!#K28\!#K2%o!#Jt&nO2S?!'S`%!s<,i!#?2$qQ9qQ?oQ?p!sB,!t3%!#K2$r!#K2%o!#K2LnQ?r!#K2c\Q?\!#K2&\!#K29q!#K2~!#K2~!#K2[c!#K2Tk!#K2o!#@C$s!#K20s!#3Z%t!#K2~!#K2~!#K2K!uu%u!#K2%Z!#K2-!#HR:u!#K2'76!sf$!#K2A5!#K266!#K2>6O3S?v!#K2+v!#K257!#K2$:Q=]!$_V6!x,$wO2S?x!#3J%!#K2&!+IC&!%aC$2S?z!u^:wO1S?{!#K2-|!#K2~!#K2&y!#K2~!#K2p!w+%}O3S?~!#K2&@0!~PH!$_VcIO2S@1O2S@!zy%e!#K2~!#K2yzQ?|!yg~!yg&z!#K2~xQ?}Q58Q?b!#K2Cz!#K2~!#K2nw!#K2~!#K2'x!#K2~!#K2&@0!#EFI@3!#K2+@!#E66@4!#K2~!#K2~!#K2m!%IE$S@5!#K2$@6!#K2~!#K2N~!#K2$@7!#K2V@8!#K22@1!#K2?@9!#K2~!#K2ow!#K22w!#K2$@:!#K28w!#K2$@;!#JX%@:O2S@<!#AI$!s<,5O2O2S@=Q9qQ@;Q@<!sB,!t3%>JO2S@>!#K2$@;!#K2K@:Q@>!#K2cwQ?w!#K2&w!#K28@=!#K2~!#K2~!#K2[~!#K2S@7!#K2o!#@C$?!#K2/@?!#3Z%@!#K2~!#K2~!#K2K!uu%A!#K2%u!#K2-!#HR9@A!#K2'=4!sf$!#K2A8!#K269!#K2>9O3S@B!#K2'@B!#K25:!#K2$>Q=\!#o>6;O2S@CO2S@D!#3J%!#K2%@!%</';!us&F!u^:CO1S@G!#K2,@H!#K2~!#K2%@E!#o>~!#o>q!w+$IO3S@J!#K2'K!~PH!#o>c!tI$LO2S@MQ1MQ@1!#K2~!#K2x@FQ@H!yg~!yg&F!#K2~xQ@IQ58Q?}!#K2B@F!#K2~!#K2m@C!#K2~!#K2&@D!#K2~!#K2'K!#EFJN!#K2,M!#E66O!#K2~!#K2~!#K2l@C!#>V%P!#K2%Q!#K2~!#K2M@J!#K2%R!#K2WS!#K23L!#K2@T!#K2~!#K2n@C!#K21@C!#K2%U!#K27@C!#K2%V!#Jt&UO2S@W!#K2%!s<+P!#?2$XQ9qQ@VQ@W!sB,!t3%!#K2$Y!#K2%V!#K2LUQ@Y!#K2b@CQ@C!#K2%@C!#K29X!#K2~!#K2~!#K2Z@J!#K2TR!#o>p;O2S@Z!#K20!%8>%@[!#o>~!#o>~!#o>L!uu$!+Ts%@A!#K2,!#HR;\!$_V+I!sf$!#K2A<!#K26=!#K2>=O3S@]!#K2+]!#K25>!#K2$BQ=[!#K26?O2S@^O2S@_!#3J%!#K2&`!#K2&?!us&a!u^:^O1S@b!#K2-c!#K2~!#K2&`!#K2~!#K2q!w+$dO3S@e!#K2'f!~PH!#K2c!tI$gO2S@h!xO$L!#K2~!#K2yaQ@c!yg~!yg&a!#K2~xQ@dQ58Q@I!#K2Ca!#K2~!#K2n^!#K2~!#K2'_!#K2~!#K2'f!#EFJi!#K2,h!#E66j!#K2~!#K2~!#K2m^!#>V%!&EA%@l!#K2~!#K2Ne!#K2%m!#K2Wn!#K23g!#K2@o!#K2~!#K2o^!#K22^!#K2%p!#K28^!#K2%q!#Jt&pO2S@r!#AI%!s<+k!#?2$sQ9qQ@qQ@r!sB,!t3%!#K2$t!#K2%q!#K2LpQ@t!#K2c^Q@^!#K2&^!#K29s!#K2~!#K2~!#K2[e!#K2Tm!#K2p?O2S@u!#K20!%8>%@v!#K2~!#K2~!#K2L!uu$w!#K2%\!#K2-!#HR:w!#o>+;!sf$!#K2A@!#K26A!#K2>AO3S@!&IX+@!&IX5=B!#K2$FQ=Z!#K26CO2S@yO2S@z!#3J%!#K2&!&I`&!&sT$2S@!%v_9@yO1S@}!#K2-~!#K2~!#K2&{!#K2~!#K2qCO2SA0O3SA1!#K2&A!~PI!#K2c!tI$3O2SA4!xO$g!#K2~!#K2y|Q@~!yg~!yg&!&IU~1xQA0Q58Q@d!#K2C|!#K2~!#K2n!&IP~!&IP'@!&IP~!&IP'A2!#EFIA5!#K2+A4!#E65A6!#K2~!#K2~!#K2m!&IP%A7!#K2$A8!#K2~!#K2MA1!#K2$A9!#K2VA!&|?3A3!#K2?A;!#K2~!#K2o!&Cy2@!&Cy%A<!#K28y!#K2$A=!#JX%A<O2SA>!#AI$!s<,7O2O2SA?Q9qQA=QA>!sB,!t3%>JO2SA@!#K2$A=!#K2KA<QA@!#K2cyQ@!&Bv&@!&Bv9A?!#K2~!#K2~!#K2ZA1!#K2SA9!#K2pCO2SAA!#K2/A!%8>%AB!#K2~!#K2~!#K2L!uu$C!#K2%w!#K2-!#HR9AC!#K2+?!sf$!#K2AD!#K26E!#K2>EO3SAD!#K2'AD!#K25F!#K2$IQ=Y!#K251]O2SAEO2SAF!#3J%!#K2%AG!sR']!us&H!u^:EO1SAI!#K2,AJ!#K2~!#K2%AG!#K2~!#K2p!w+%KO3SAL!#K2'M!~PH!#K2b!tI%NO2SAOQ1MQA3!#K2~!#K2xAHQA!,&>~!,&>$AH!#K2~xQAKQ58QA0!#K2BAH!#K2~!#K2mAE!#K2~!#K2&AF!#K2~!#K2'M!#EFJP!#K2,O!#E66Q!#K2~!#K2~!#K2lAE!#>V%R!#K2%S!#K2~!#K2NL!#K2%!'<RVSAU!#K23N!#K2@V!#K2~!#K2nAE!#K21AE!#K2%W!#K27AE!#K2%X!#Jt&WO2SA!1Wd%!s<,R!#?2$ZQ9qQAXQAY!sB,!t3%!#K2$[!#K2%X!#K2LWQA[!#K2bAEQAE!#K2%AE!#K29Z!#K2~!#K2~!#K2[L!#K2TT!#K2o!#@C$\!#K20!%8>%A]!#K2~!#K2~!#K2K!uu%^!#K2$AC!#K2,!#HR;^!#K2+C!sf$!#K2AG!#K26H!#K2>HO3SA_!#K2+_!#K25I!#K2$LQ=X!#K252XO2SA`O2SAa!#3J%!#K2&b!sR&!'bR$2SAc!u^:`O1SAd!#K2-e!#K2~!#K2&b!#K2~!#K2p!w+%fO3SA!,,7'Ah!~PH!#K2b!tI%iO2SAj!xO$N!#K2~!#K2ycQA!'f6~!'f6$Ac!#K2~xQAfQ58QAK!#K2Cc!#K2~!#K2n`!#K2~!#K2'a!#K2~!#K2'!'fhISAk!#K2,j!#E66l!#K2~!#K2~!#K2m`!#>V%m!#K2%n!#K2~!#K2Ng!#K2%o!#K2Wp!#K23i!#K2@q!#K2~!#K2o`!#K22`!#K2%r!#K28`!#K2%s!#Jt&rO2SAt!#AI%!s<+m!#?2$uQ9qQAsQAt!sB,!t3%!#K2$v!#K2%s!#K2LrQAv!#K2c`QA`!#K2&`!#K29u!#K2~!#K2~!#K2[g!#K2To!#K2o!#@C$w!#K20!%8>%Ax!#K2~!#K2~!#K2K!uu%y!#K2%^!#K2-!#HR:y!#K2'1]!-v`%!#K2?J!#K26K!#K2>KO3SAz!#K2+z!#K25L!#K2$OQ=W!#K255bO2SA{O2SA|!#3J%!#K2&}!sR&!+,}$2SA~!u^:{O1SB0!#K2,B1!#K2~!#K2&}!#K2~!#K2p!w+$B2O3SB!']`'B4!~PH!%Onc!tI$5O2SB6!xO$i!#K2~!#K2y~QB!#FS~!#FS%~!#K2~xQB2Q58QAf!#K2C~!#K2~!#K2n{!#K2~!#K2'|!#K2~!#K2&B!']tJB7!#K2+B6!#E65B8!#K2~!#K2~!#K2m{!#>V$B9!#K2$B:!#K2~!#K2MB!']t%B;!#K2VB<!#K22B5!#K2?B=!#K2~!#K2o{!#K22{!#K2$B>!#K28{!#K2$B?!#JX%B>O2SB@!#AI$!s<,9O2O2SBAQ9qQB?QB@!sB,!t3%>JO2SBB!#K2$B?!#K2KB>QBB!#K2c{QA{!#K2&{!#K28BA!#K2~!#K2~!#K2ZB!'V`TB;!#K2o!#@C$C!#K2/B!%8>%BD!#K2~!#K2~!#K2K!uu%E!#K2%y!#K2-!#HR9BE!#K2'2X!sf$!#K2AM!#K26N!#K2>NO3SBF!#K2'BF!#K25O!#K2$RQ=V!#o>6!x,$GO2SBH!#3J%!#K2%BI!sR&!+QP$2SBJ!u^:GO1SBK!#K2-L!#K2~!#K2%BI!#K2~!#K2j!#:x$M!#K#'N!~EH!#o3c!xD$OO2SBPQ1MQB5!#K#~!#K#xBJQB!-53~!-53$BJ!#K#~xQ69Q58QB!'TGCBJ!#K#~!#K#mBG!#K#~!#K#&BH!#K#~!#K#'N!#E;JQ!#K#,P!#E'6R!#K#~!#K#~!#K#lBG!#3~%S!#K#%T!#K#~!#K#NM!#7,%U!#K#WV!#K#3O!#K#@W!#K#~!#K#nBG!#K#1BG!#K#%X!#K#7BG!#K#%Y!#Ji&XO2SBZ!#K#%!s<+S!#?#$[Q9qQBYQBZ!sB,!t3%!#K#$\!#K#%Y!#K#LXQB\!#K#bBGQBG!#K#%BG!#K#9[!#K#~!#K#~!#K#[M!#K#TU!#o3pIO2SB]!#K#0]!s=&^!#o3~!#o3~!#o3L!u^$_!#K#$BE!#K#,!#HG;_!%Oc+b!sf$!#K#AP!#K#6Q!#K#>QO3SB`!#K#+`!#K#5R!#K#$U!-k;&!+s',!+g-'BG!#8b%!2t1%7!$=b8f0!#MI+!0$~%1SBb!uK-!vc$4!#L7%;KQBaO2SBc!sz>!0&b$B!$;~-B!$;~~!$;~&Bc!#Kf~!#Kf>;g!~IH!#;N&SBf!#K-N;l!x?$O!x?&g!#Js~!#Jss7HQB!$;$~!$;$$7!$_4~!#Pr'!+=9D7!$_4~!$_4n2mQ61Q!+{B~!+{B%Ba!#Ej~!#Ej&B!%OOJBh!#E2+Bg!#Dz6iQ!+zO~!+zO`!#Dz/2m!#Dz12m!#Dz%j!#Dz72m!#Dz%k!#Dd&jO2SB!02@%!s<,G!#Dz$mQ9qQBkQBl!sB,!t3%!#Dz$n!#Dz%k!#DzLjQBn!#Dzb2!zz$!#Dz$2m!#Dz9m!#Dz~!#Dz~!#DzZ;8!#DzTM!#Dzi;:!#Do+B!$X}~!$X}~!$X}:!,+N-LQ!,+0$B_!#DY,!#A::=lO1Q!#B#/!#DL4S!#DL6T!#DL>TO3SBo!#DL+o!#DL5Ue!,Y19!s$1g03Z^!t50!,T/$!t8$O2SBpQ<oQ2GQBpQ<q!s/'s!s/'w!s/'z!s/'~!s/&=2!s/'6!s/'9!s/'=!s/'A!s/'E!s/'H!s/'K!s/'N!s/'Q!s/'TQ2`QBp!0h#:!s$/SBqO4SBreSBsQBrg03[mSBtp,2fxQ1dg03]?SBuQ39!s%W96O1SBvO!/$#AO1SB!vG$!1#\%!s/15A!sA7`Q2E!uW%SBx!uB'y!sG$3Q;@O1Q:=Q;@Q8pO2!s<6s!s<8}!s<797!s<7;=O2!tT$!s<%!/9l/BzQ;BQ<QQBqp+04:Q87Q88!,MA$Q2:!1'g-g03^USB{Q8\Q2=O1SB|Q2G!t[$C!+Zk$!s4,!3ff'B}!s<'g!sE,5{O1SB~!s7-|O1SC0!s7-}O1SC!sx-5~O1SC2!s7,60O1SC3!s7'[!s@,7SO1SC4!s7'vQ;=Q8\Q8w!2Kg$C5O1O2SC6!sG'\Q1BQ!2pg%C7!sn,8FO1SC8!s7-GO1SC9!s7-HO1SC:!s7-IO1SC;!s7-JO1SC<!s7-KO1SC=!s7-LO1SC>!s7-MO1SC?!s7-NO1SC@!uF,8[!u'&!/0k+!2MF,!37~5CA!ui%B!sj%g03_dSCC!0jd$QC6O2!sw'3!sX$2SCD!sQ+a2SCEQ1]!ys$SCF!tV&!s:%8yO!wZ'CC!0a#&!z/&!v|-11!s%?3tO!|t5CG!s,%H!yn,!uj'!sA'I!z1/8V!s40W!s40X!s40YO1Q2`!{r%!#3h0CJO3!s$SSCKQ2Gg03b@SCLg03cLSCM!,J4%61!/7x'CLQ!s=%2IQ!0n6$8UO1!sB25b!sB'T!sB4!0q''8S!sB41]!sB'R!sB4=C!sB'Q!sB5?!sB'P!sB5;!sB'O!tv5!u:$C@!sY34!s=$?!s=276!s=$>!s=2<|!s=$4!t&3`!tF&61!tF4<uQ61QB}O4Q2`QCL!#9-@SCNQBvQ!,ZD$!,h9'!,h$'!,go'!,g^'!,gM'!,g<'!,g''!,fr'!,fa'<OQ!,\84!z`%;H!z`%O!,\%5!+io%!sB8A!s=85{!s=9|!s=9}!s=9~!s=860!s=9!to97S!s=88D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9!w6:T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=%!,nz8!s$cSCP!t?$nQ8h!s/'e!s/&9!tZ%nQ<v!s/'y!s/'}!s/&=1!s/'5!s/'8!s/'<!s/'@!s/'D!s/'G!s/'J!s/'M!s/'!t^'=SQ2`Q<n!#3oBQ!s/'!4G[$f!tm$nO2SCSQ!,[s$!uA%8h!vz%!s=/8e!s=&`QCS!#DW%CTQCQ!sq&!s%%;@Q1xO2SCUQ64O2SCVQ;@O2SCWQ2hQ!s4$!s/$UQ64Q2h!sV%!1#1$O4!/Y}$97!tK&!sYA[Q1YO4!#fj$8}!sYJ76!t4'8s!sYJ2X!t4+p!uu&W!w-,SCXO9SCYQ:zQ4sQ2fg03dXSCZQ4y!/Y2$2SC[!t$$!s9+Q!sU$O4SC\O2Q1?QC[g03egSC]Q1dQBuQBwQ5AQByQBzg03fnQ2:!#G#%3f!te$7O2QBqO5SC^Q!/ZC&8QC\O3dQ5Bg03h@SC_Q16f0O1Q16f1O!1qU$?Q16f2O1f1f0!/^+'6@f3f2O2!s/%1O2O3SC`!#SQ$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!1LG%SCaQC`!sB&4O1!t$$!sB&g03h^!2GB%3f0!#]T/!s-%0i2t2b!#Ro$ti2u2b!2oJ$u!s+$iSCbQ!uM4CapB112t!s+$u!s+$iSCcf0Q1<Q2;Q1GQ2:O1SC!1L3&2:O!2+j&!1tW$2;!uO$Q1<QCdO2O3d!2qF%JSCef4f3!u&&!3M,,1Lg03iBSCf!,qr%;!,tX-Cgg03jMSChQCYO1SCi!w4%LQ2!'WI&!4Sw$3kWSCjg03leQ;Bg03n3O2SCkQCiO2O2!1Ci$ClQ!/^,&!wK%SCm!/^9%!2XW%SCn!#XG,0!tl%o<SCo!#So+CgQCYO4!1R>4!2Z31SCp!sD'f0Q!/Va$Cgg040FSCq!uF&rO2O1g041NSCsQC!1w$%g042[SCt!sK&uO3!sx$!#W,$!#X5%!uL$!vd,Q!v_+<!v_0vQ!vR0!uy+!up+>!up'w!up2Q!uk0v!uk:<!uk3x!uk5vQ!u^%QCsQC!2;W&!uL:!1VJI>!tE3y!1VM9!%bm%!1VM=@!xx%zO!1VPLSC{f0!w>3>!w>0|!w>=CzO3SC}!w5@|!w5/Cy!vr5|!vr/|!vr;!to0?!to0~QCif1!to5!v6+!2_>%SD0!tx@~!y/:!2`m1SD1!u;+!/_W&C~!u;/~!u;9!y#J!4-&1SD2!y#:!4-,C4D!y#$D3!y#OD4f0!w0,A!w0/D5QCif3!w051@f6f1O2QD3O3SD6!w,?!s~%B!s~07!w@/D2!v}+4!v}&D7!v}-D7!v}:!tc57!#g5$!v&$!2c&%SD8!tlEC!tl09!y-:!2dl1SD:!u/+5!u/'9!u//9!u/7!y+J!40M1SD;!y+:!40PC4!40PRSD<f0!vy39!vy-!3\:%SD=!vyEF!vy0>!xg0;!v^+8!v^'>!v^/>!v^8!t58G!t50?!x0:!4]r1SD@!tP+9!tP'?!tP/?!tP5!x-J!4391SDA!x-:!43<C4!43<RSDBf0!vB6I!vB0C!wQ0A!v#+<Q!/ni-J!sZ0D!v:/D!v:7!u}3K!u}3E!t7+=Q1G!#ev$DFg043dSDGQ!s%I!sx&=~g044lSDHQ61!#CD%!vQ%K!2@F,!5#>$O3SD!02P%O3Q>^Q!s[72J!sH,yQ!s}=6f!sx&!sV,?E!sV?j!sV&K!sV,`!sV?m!sV&L!sV,{!sV?q!sV&M!sV+@G!uX9O!sH,b!sH9R!sH,}!sH9U!sH+AI!sH9Y!sH,d!sH9[!sH+B0!sH9]!sH,K!sH9_!sH+1GQ9^O1SDN!sP%!33&,DO!z]+SDP!#}i'!{^&!zM2!{^+K!{^0QQB|!{^+Q!{^'N!{^>!4dB1SDR!t7+>QDFQ!{QU!uy6LQ!{9CL!{9DLQ!{'CLQ!zuCLQ!zgCLQ!zYCL!zYDL!zYDL!zYDL!zYDL!zYDL!zYDL!zY-SDSQDNQ!zD-!#7n$ef0O1SDTQDP!2Ca%9^Q1x!y`5!3n_3!y]&?!y]lM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!y]DM!#580f0O1!y^1!2I`$Q2mQ9_O6SDU!#5+&!#3s5SQBd!sd/SDVQCbQ!#Xs'!sO$!#Xk%=!#Xk2>!#Xk'DFO!#Xk/DW!#DQ&A!sP$=!2O@&<!sm$dO3QDFO3SDX!05z%DFQ1=!{L5O!{L:Af0!{KiO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{KDO!{K/!za1!{G$Zf1Q2>f0O6SDY!yN5N!yN:@!{8$!yOgN!yODN!yODN!yODN!yODN!yODN!yODN!yODN!yODN!yODN!yODN!yODN!yODN!yO=SDZp+04HQ1cg045iSD[!2D?]!s['2dsQ=!xL7P!y8&SD\O2SD]f0!$jc~!$jc&2mQ=yO2SD!+<%b!$B|E!,|m'!$UND1MQ;:Q>SO2!$Ax$!0B]~!0B]gSD_Q!,aO,1aO2SD`!vz$eQ7bQ64!x^$4!$bZ%=y!1P;'SD!yB%!#T$%i!xd~!xd+><!tA&!xc~Q!,rY%:!xcO>Tf0!xb~!xbq!u#$D!vh&eQ3fQ24QD]O2g047?SDbQ61QD\O2O6OCSDc!5H;N!#9E0]O3SDdQDd!-i;$<SDeQ!#4<_!#:LAQ!#:L,SDf!#4d$>Z!sP8!#:T$SDgO2SDh!#4d~!#4d/>ZO2SDi!#4d~!#4d%a!#4dRq!#4d~!#4dqjQ1MQD`!vm$!#4W6>Z!#4W,k!#4W~!#4W8g!#4W~!#4W&i!#4WUr!#4W~!#4Wvl!#4W2hO2Q!#4R%g!#4R&l!#4RQQDfQ>^QDhO3SDmQD!5`P'Dn!#4Oc!#4RAR!#GxCR!#Gx,SDo!#4t%u!sr9!#4t%pO2SDq!#4t~!#4t0uO2SDr!#4t~!#4t%|!#4tQ?=!#4t~!#4tqs!#4t&u!#4t9u!#4t,t!#4t~!#4t7?3!#4t~!#4t%!,<F%!#4tO?>!#4t~!#4tu?8!#4t2q!#4t+p!#4t&u!#4tSoQ>yQDqO3SDvQDv!#4t'w!#4tf!#4wAS!#4wCS!#UqCS!#Uq,SDx!#5A$?A!sP9!%MC$DyO2SDz!#5A~!#5A/?AO2SD{!#5A~!#5A$!,12'!#5AKX!#5A~!#5Aq|!#5A%?A!#5A8?A!#5A,}!#5A~!#5A8N!#5A~!#5A&P!#5AUY!#5A~!#5AvS!#5A2z!#5A+y!#5A&~!#5ASxQ?EQDzO3SE0QE!5r0'E1!#5Ai!#5DAT!#5DCT!#5DCT!#d7CT!#d7,SE2!#5f%\!sP9LO2O2SE3O2SE4!#5f~!#5f0\O2SE5!#5f~!#5f%c!#5fRs!#5f~!#5fpE6!#5f&\!#5f9\!#5f+E7!#5f~!#5f8i!#5f~!#5f&k!#5fUt!#5f~!#5fvn!#5f1E4!#5f'E3!#5f%E8!#5fRE2Q?`QE4O3SE9QE9!#5f':!#5fl!#5iAU!#5iCU!#5iCU!#5iCU!#rzCU!#rz,SE!/M-$Q?w!sP9M!#63$<O2SE=!#63~!#630wO2SE>!#63~!#63%~!#63Q@?!#63~!#63q?!#63&w!#639w!#63,@!#63~!#637@5!#63~!#63%!+T2%!#63O@@!#63~!#63u@:!#632=!#63+<!#63&A!#63S;Q?{QE=O3SEBQEB!#63'C!#63o!#66AV!#66CV!#66CV!#66CV!#66CV!$&2CV!$&2,SED!#6X$@C!u$9O!#6X$EO2SEF!#6X~!#6X/@CO2SEG!#6X~!#6X$!+J5'!#6XKZ!#6X~!#6XqH!#6X%@C!#6X8@C!#6X,I!#6X~!#6X8P!#6X~!#6X&R!#6XU[!#6X~!#6XvU!#6X2F!#6X+E!#6X&J!#6XSDQ@GQEFO3SEKQEK!#6X'L!#6Xr!#6[AW!#6[CW!#6[CW!#6[CW!#6[CW!#6[CW!$9gCW!$9g,SEM!#6}%!uJ:!'/%$ENO2SEO!#6}~!#6}0^O2SEP!#6}~!#6}%e!#6}Ru!#6}~!#6}qQ!#6}&^!#6}9^!#6},R!#6}~!#6}8k!#6}~!#6}&m!#6}Uv!#6}~!#6}vp!#6}2O!#6}+N!#6}&S!#6}SMQ@bQEOO3SETQET!#6}'U!#6}u!#7$AX!#7$CX!#7$CX!#7$CX!#7$CX!#7$CX!#7$CX!$IiCX!$Ii,SEV!#7J%!uJ9!$Iq$SEWO2SEX!#7J~!#7J0yO2SEY!#7J~!#7J$!'z@'!#7JJAA!#7J~!#7JqZ!#7J&!$FZ9@!$FZ,E[!#7J~!#7J7A7!#7J~!#7J%!'oc%!#7JOAB!#7J~!#7JuA<!#7J2X!#7J+W!#7J&\!#7JSVQ@}QEXO3SE]QE]!#7J'^!#7Jx!#7MAY!#7MCY!#7MCY!#7MCY!#7MCY!#7MCY!#7MCY!#7MCY!$Z8CY!$Z8,SE_!#7o$A!uJ9!$Z@$SE`O2SEa!#7o~!#7o/AEO2SEb!#7o~!#7o%L!#7oR\!#7o~!#7oqc!#7o%AE!#7o8AE!#7o,d!#7o~!#7o8R!#7o~!#7o&T!#7oU]!#7o~!#7ovW!#7o2a!#7o+`!#7o&e!#7oS_QAIQEaO3SEfQEf!#7o'g!#7o{!#7rAZ!#7rCZ!#7rCZ!#7rCZ!#7rCZ!#7rCZ!#7rCZ!#7rCZ!#7rCZ!$k+CZ!$k+,SEh!#8<%!uJ9!$k4$SEiO2SEj!#8<~!#8<0`O2SEk!#8<~!#8<%g!#8<Rw!#8<~!#8<ql!#8<&`!#8<9`!#8<,m!#8<~!#8<8m!#8<~!#8<&o!#8<Ux!#8<~!#8<vr!#8<2j!#8<+i!#8<&n!#8<ShQAdQEjO3SEoQEo!#8<'p!#8<~!#8?A[!#8?C[!#8?C[!#8?C[!#8?C[!#8?C[!#8?C[!#8?C[!#8?C[!#8?C[!$|EC[!$|E,SEq!#8a%!uJ9!$|M$SErO2SEs!#8a~!#8a0{O2SEt!#8a~!#8a$B!$zQRBC!#8a~!#8aqu!#8a&{!#8a9{!#8a,v!#8a~!#8a7B9!#8a~!#8a%!'7%%!#8aOBD!#8a~!#8auB>!#8a2s!#8a+r!#8a&w!#8aSqQB0QEsO3SExQEx!#8a'y!#8a~!#8dD\!#8dC\!#8dC\!#8dC\!#8dC\!#8dC\!#8dC\!#8dC\!#8dC\!#8dC\!#8dC\!%6'C\!%6',SEz!#9-$B!uJ:_O2O2SE{O2SE|!#9-~!#9-/BGO2SE}!#9-~!#9-%M!#9-R]!#9-~!#9-q~!#9-%BG!#9-8BG!#9-+F0!#9-~!#9-8S!#9-~!#9-&U!#9-U^!#9-~!#9-vX!#9-2|!#9-+{!#9-%F1!#9-SzQBKQE|O3SF2QF2!#9-&F3!#9-~!#9-$!#91A]!#91C]!#91C]!#91C]!#91C]!#91C]!#91C]!#91C]!#91C]!#91C]!#91C]!#91C]!%H6C]!%]c-F4!#9S$2mQD!$7I~!$7I02mO2SF!$f/~!$f/%!2Hw'!#93J;:!#93~!#93pF!$f/&2m!#9382m!#93,!$f/~!$f/8BG!#93~!#93&M!#93U!#n4~!#n4vBj!#931DOO2SF8!#96$!%p&,F9!#9>$:!#9>RF4!%Sy&SF;QF;!#9>'<g048USF=!%{jF`!4dEG`!%{gC!7KqPSF>fPQF=!tg>_!%\D9QQ!7kN'!tx7!5|X&!7je:QO5!u:31@fS!&&8,!5|xHSF?!#<_I!#<bA^!%W`&F@O2SFAO3SFB!#<k8^!%JM&FCO2SFDO3SFE!#<t8^!%=&&FFO2SFGO3SFH!#<}8^!%/:&FIO2SFJO3SFK!#=-8^!$x}&FLO2SFMO3SFN!#=78^!$jC&F!{^$PO3SFQ!#=@8^!$[<&FRO2SFSO3SFT!#=I8^!$Kh&FUO2SFVO3SFW!#=R8^!$;o&FXO2SFYO3SFZ!#=[8^!$'Q&F[O2SF\O3SF]!#=d8^!#rf&F^O2SF_O3SF`!#=m8^!#aV&FaO2SFbO3SFc!#=v8^!#Oy&FdO2SFeO3SFf!~<,gQ:|!|/5^!|/:PQ2>QFg!%_n&FhQ1!7tXOQFgQFg!#3T'i!|l%QFg!tC$O2SFj!|p@PO5SFk!|s336!ub&`!|m5SFlQ2eQ!7n&&QFgO3SFmO2SFnO2SFoO2SFpO2SFqf?Q:|QFiQFpf0!s1$jQFoQ:|!5:g$QFg!0T^%F@!~G%!s=+!0#G$FCO5SFr!s@1u!s@$FO5SFs!s@0!/7c$FIO5SFt!s@1\!s@$LO5SFu!s@1w!s@$OO5SFv!s@0!,|5$FRO5SFw!s@1^!s@$UO5SFx!s@1!uC%XO5SFy!s@0!+h_$F[O5SFz!s@1`!s@$^O5SF{!s@1{!s@$aO5SF|!s@0!'U<$FdO5SF}!s=,2m!#:K-5SF~O2SG0O2SG1O2SG2O2SG3O2SG4O2SG5O2SG6O2SG7O2SG8O2SG9O2SG:O2g048oSG;!t$$f!wl+!#FE$Q!s>&c!s>,BGQFe!s>'`!s>,A{QFb!s>']!s>-`QF_!s>'Z!s>-EQF\!s>'W!s>,@yQFY!s>'T!s>-^QFV!s>'Q!s>-CQFS!s>'N!s>,?wQFP!s>'K!s>-\QFM!s>'H!s>-AQFJ!s>'E!s>,>uQFG!s>'B!s>-ZQFDg04:CSG<!#9?&y!sF,!#DD~Q4!3?~&!t@$!4B&~xQ>3Q9C!%i]O!th$>SQ>SO!3,?k!'?z~1!0v0~!0v0&!-XWD>:Q>;!1;'/31O3SG!5gl$!#MM~!#MMZG>!vV~!vV%!0`JDQ>?Q>@!18o/!vV%?!tt$!z'~!z'\1MQ>DQ5KO2eSG@O8QG>QG!#39~!#39$!0;lDQ>eQ>fQ!z1~!z1dA!#TL2D!,hF$!#T;~!#T;,!0:DDQ>jQ>kQ!z=~!z=gl!z='B!#Rf%FDO2SGC!#dv%FCO2SGDO6SGE!w70!3US$>D!%ni$GF!wH&=y!#NA'!wJ~!wJ&!tR&<!075$1MQ>g!tO&!#;Na!3\OV!%x_$!%p^,!sS@iQ!%~q-!#<<F!uc&TQ>q!uc&rQ>!/LF$!#<I~!#<Im5ZQ!y>%>l!wm&eQGCQGDO6O=!#5Q~!#5Q-!2ykD?1Q?2!#5Q~!#5QcG!#5Q3t!#5Q~!#5Q2!/|cDQ?6Q?7!#5Q~!#5Qe?8!#5Q&H!#5Q&GO2SGI!#5Q&FO2SGJO6SGK!#5Q9uO2SGL!wH&!#5Q~!#5Q=!/%l&3!#5Q~!#5QG|!#5QG!%l8$!#5QX?=!uc&>!#5Q~!#5QyL!z3&!#5Q'IQGJ!#5Q~!#5Q1!/hRDQ?LQ?M!#5Q~!#5QcM!#5Q3}!#5Q~!#5Q3!/g&CQ?QQ?R!#5Q~!#5QfS!#5Q&N!#5Q&JO2SGO!#5Q&IO2SGPO6SGQ!#5Q8?AO2SGR!wH&!#5Q~!#5Q<?!-l3&N!#5Q~!#5QF!%qK,!#5Q?P!#5Q]X!uc&Y!#5Q~!#5QyR!z3&!#5Q'OQGP!#5Q~!#5Q2!0ktD?gQ?h!#5Q~!#5QcS!#5Q2E7!#5Q~!#5Q3!/QICQ?lQ?m!#5Q~!#5Qfn!#5Q&T!#5Q&MO2SGU!#5Q&LO2SGVO6SGW!#5Q9\O2SGX!wH&!#5Q~!#5Q=!-VR%?i!#5Q~!#5QGc!#5QHk!#5Q]!0]s%?t!#5Q~!#5QyX!z3&!#5Q'UQGV!#5Q~!#5Q2!0V;D@3Q@4!#5Q~!#5QcY!#5Q3@!#5Q~!#5Q2!/;hDQ@8Q@9!#5Q~!#5Qe@:!#5Q&Z!#5Q&PO2SG[!#5Q&OO2SG\O6SG]!#5Q9wO2SG^!wH&!#5Q~!#5Q=!-@q&5!#5Q~!#5QG~!#5QG!%kQ$!#5QX@!0H:%@@!#5Q~!#5Qy^!z3&!#5Q'[QG\!#5Q~!#5Q1!/#WDQ@NQ@O!#5Q~!#5Qc_!#5Q3I!#5Q~!#5Q3!-~/CQ@SQ@T!#5Q~!#5QfU!#5Q&`!#5Q&SO2SGa!#5Q&RO2SGbO6SGc!#5Q8@CO2SGd!wH&!#5Q~!#5Q<@!-'8&P!#5Q~!#5QF!%oM,!#5Q?R!#5Q]!#r2%@[!#5Q~!#5Qyd!z3&!#5Q'aQGb!#5Q~!#5Q2!0&yD@iQ@j!#5Q~!#5Qc!$SF3ER!#5Q~!#5Q3!-hNCQ@nQ@o!#5Q~!#5Qfp!#5Q&f!#5Q&VO2SGg!#5Q&UO2SGhO6SGi!#5Q9^O2SGj!wH&!#5Q~!#5Q=!,mW%@k!#5Q~!#5QGe!#5QHm!#5Q]!#r2%@v!#5Q~!#5Qyj!z3&!#5Q'gQGh!#5Q~!#5Q2!$;gDA5QA6!#5Q~!#5Qck!#5Q3[!#5Q~!#5Q2!-RmDQA:QA;!#5Q~!#5QeA<!#5Q&l!#5Q&YO2SGm!#5Q&XO2SGnO6SGo!#5Q9yO2SGp!wH&!#5Q~!#5Q=!,Wv&7!#5Q~!#5QF!%l$,!sS?!%f}$!#5QXA!#r2%AB!#5Q~!#5Qyp!z3&!#5Q'mQGn!#5Q~!#5Q1!->\DQAPQAQ!#5Q~!#5Qcq!#5Q3d!#5Q~!#5Q3!-=4CQAUQAV!#5Q~!#5QfW!#5Q&r!#5Q&\O2SGs!#5Q&[O2SGtO6SGu!#5Q8AEO2SGv!wH&!#5Q~!#5Q<A!,B=&R!#5Q~!#5QGL!#5QHT!#5Q]!#r2%A]!#5Q~!#5Qyv!z3&!#5Q'sQGt!#5Q~!#5Q2!/A~DAkQAl!#5Q~!#5Qcw!#5Q3m!#5Q~!#5Q3!-#SCQApQAq!#5Q~!#5Qfr!#5Q&x!#5Q&_O2SGy!#5Q&^O2SGzO6SG{!#5Q9`O2SG|!wH&!#5Q~!#5Q=`!~l&m!#5Q~!#5QGg!#5QHo!#5Q]!#r2%Ax!#5Q~!#5Qy!,w9$r!#5Q+yQGz!#5Q~!#5Q2!/+EDB7QB8!#5Q~!#5Qc}!#5Q3v!#5Q~!#5Q2!,irDQB<QB=!#5Q~!#5QeB>!#5Q&~!#5Q&bO2SH0!#5Q&aO2SH1O6SH2!#5Q9{O2SH3!wH&!#5Q~!#5Q={!~l%B9!#5Q~!#5QF!%cg,!sS?!%^d$!#5QXB!#r2%BD!#5Q~!#5Qx!y>%B>!#5Q'H0QH1!#5Q~!#5Q1!,UlDQBQQBR!#5Q~!#5QbH4!#5Q2F0!#5Q~!#5Q3!75$DBVQBW!#5Q~!#5QfX!#5Q%H5!#5Q&eO2SH6!#5Q&dO2SH7O6SH8!#5Q8BGO2SH9!wH&!#5Q~!#5Q<BG!~l&S!#5Q~!#5QGM!#5QHU!#5Q]]!uc&^!#5Q~!#5Qy9!z3&!#5Q'6QH7!#5Q~!#5Q1!3@;J!#5Q~!#5Qc:!#5Q3!$QI~!$QI3!,D'DQBhQBi!#5Q^!%PY~!%PY'!#5Q&;QF8QF9O6SH<!#5;82mO2SH=!w2&!#5;~!#5;<!6bW&BG!#5;~!#5;F!%\:,!#5;?M!#5;\;:!uc&!#`d~!#`dy!y>%Bj!#5;'!yt&O=Q:|QFrQG:!%?w&f!%Gf'!%C72!s>+!%C71!s>+!%C71!s>,!%C70!s>,!%C70!s>+!%C71!s>,!%C70!s>,!%C70!s>+!%C71!s>,!%C70!s>,!%C70!s>+!%C7%<QFBQ>!u6-!|v~!|v$!%A,%ZQ>Z!%Bo~xQ>aQ9C!'whO!th%qQ>q!%Bo~!%BopGAQGBO8!s-%QGGQ!$}d8l!$}d$H>Q!$}d$>Z!#6Y~!#6Y8g!$}d-!tO%!#6Y~!#6Y:!%3b$!$}dOa!#6YTr!$}d/q!#6Y~!#6Yv!y>$?8!wm&!$}d/!z#%MQ!$v:8l!$v:$H!'E<$}!z#~!z#?!$v:,!z#~!z#G!$v:P!z#Y!$v:,!z#~!z#y!y>$?S!z#,!$v:+!z#%SQ!$nh8l!$nh$H@Q!$nh$!z#~!z#?!$nh+!z#~!z#H!$nhO!z#Y!$nh,!z#~!z#y!y>$?n!z#,!$nh+!z#%YQ!$g>8l!$g>$HA!z#$@!z#~!z#@!$g>+!z#~!z#H!$g>O!z#X!$g>-!z#~!z#y!y>$@:!z#,!$g>+!z#%_Q!$_l8l!$_l$HB!z#$I!z#~!z#?!$_l,!z#~!z#G!$_lP!z#Y!$_l,!z#~!z#y!y>$@U!z#,!$_l+!z#%eQ!$XB8l!$XB$HC!z#$R!z#~!z#@!$XB+!z#~!z#H!$XBO!z#Y!$XB,!z#~!z#y!y>$@p!z#,!$XB+!z#%kQ!$Pp8l!$Pp$HD!z#$[!z#~!z#@!$Pp+!z#~!z#G!$PpP!z#X!$Pp-!z#~!z#y!y>$A<!z#,!$Pp+!z#%qQ!$IF8l!$IF$HE!z#$d!z#~!z#?!$IF,!z#~!z#H!$IFO!z#Y!$IF,!z#~!z#y!$PS&!z#+!$IF+!z#%wQ!$At8l!$At$HF!z#$m!z#~!z#@!$At+!z#~!z#H!$AtO!z#Y!$At,!z#~!z#y!y>$Ar!z#,!$At+!z#%}Q!$:J8l!$:J%G!z#$v!z#~!z#@!$:J+!z#~!z#G!$:JP!z#X!$:J-!z#~!z#y!y>$B>!z#+!$:J,!z#$H4Q!$2x8l!$2x%HQ!$2x$!z#~!z#>!$2x,!z#~!z#H!$2xO!z#Y!$2x,!z#~!z#y!y>$BX!z#,!$2x+!z#%:Q!$'d8l!$'d%I!z#$!#f/~!#f/>!$'d,!z#~!z#G!$'dP!z#X!$'d-!z#~!z#y!y>$Bj!z#+!$'d0sQG9!$'d,!&L2%!$'d3!s>'!$'d2!s>'!$'d2!s>+!$'d1!s>+!$'d1!s>'!$'d2!s>+!$'d1!s>+!$'d1!s>'!$'d2!s>+!$'d1!s>+!$'d$<QFEQ!2ul$!s>%!$'L~!$'L,uQ>u!$'L~xQ>|Q9C!+n@O!th$?=Q?=!$'L~!$'LqGQGHO8!s-%!#|K;?8!#|K%JQ!#|K%u!#6A~!#6A7?3!#|K/u!#6A~!#6A=!$&w$!#|KP|!#6AS?>!#|K-?=!#6A~!#6Av!y>$?S!wm&!#|K/!z#%!#|K9?8!#|K%KQ!#|K%!z#~!z#>!#|K,!z#~!z#G!#|KO!z#Y!#|K+!z#~!z#z!y>$?n!z#,!#|K+!z#%!#|K9?8!#|K%LQ!#|K%!z#~!z#>!#|K,!z#~!z#G!#|KO!z#X!#|K,!z#~!z#z!y>$@:!z#,!#|K+!z#%!#|K9?8!#|K%MQ!#|K%!z#~!z#=!#|K-!z#~!z#F!#|KP!z#Y!#|K+!z#~!z#z!1rc$U!z#,!#|K+!z#%!#|K9?8!#|K%NQ!#|K%!z#~!z#>!#|K,!z#~!z#G!#|KO!z#Y!#|K+!z#~!z#z!y>$@p!z#,!#|K+!z#%!#|K9?8!#|K%OQ!#|K%!z#~!z#>!#|K,!z#~!z#F!#|KP!z#X!#|K,!z#~!z#z!0lA$<!z#,!#|K+!z#%!#|K9?8!#|K%PQ!#|K%!z#~!z#=!#|K-!z#~!z#G!#|KO!z#Y!#|K+!z#~!z#z!y>$AW!z#,!#|K+!z#%!#|K9?8!#|K%QQ!#|K%!z#~!z#>!#|K,!z#~!z#G!#|KO!z#Y!#|K+!z#~!z#z!y>$Ar!z#,!#|K+!z#%!#|K9?8!#|K%RQ!#|K%!z#~!z#>!#|K,!z#~!z#F!#|KP!z#X!#|K,!z#~!z#z!y>$B>!z#+!#|K,!z#$!#|K:?8!#|K%SQ!#|K%!z#~!z#=!#|K-!z#~!z#G!#|KO!z#Y!#|K+!z#~!z#z!y>$BX!z#,!#|K+!z#%!#|K9?8!#|K%TQ!#|K%!z#~!z#=!#|K-!z#~!z#F!#|KP!z#X!#|K,!z#~!z#z!y>$Bj!z#+!#|K0tQG8!#|K+!'I=&!#|K2!s>+!#|K1!s>+!#|K1!s>,!#|K0!s>,!#|K0!s>+!#|K1!s>,!#|K0!s>,!#|K0!s>+!#|K1!s>,!#|K$<QFHQ!3Nm$!s>%!#|3~!#|3+!t@$!#|3~xQ?HQ9C!,]2O!th%XQ?X!#|3~!#|3qMQGNO8!s-%!#u2<S!#u2%UQ!#u2$?A!#6%~!#6%8N!#u2-!tO%!#6%~!#6%:PQ!#u2R!yZ+!#6%MY!#u2/X!#6%~!#6%v!y>$?n!wm&!#u2/!z#%!#u2:S!#u2%V!z#$@!z#~!z#@!#u2+!z#~!z#H!#u2N!z#Y!#u2-!z#~!z#y!y>$@:!z#,!#u2+!z#%!#u2:S!#u2%W!z#$I!z#~!z#?!#u2,!z#~!z#G!#u2O!z#Z!#u2,!z#~!z#y!y>$@U!z#,!#u2+!z#%!#u2:S!#u2%!&wD$R!z#~!z#@!#u2+!z#~!z#H!#u2N!z#Z!#u2,!z#~!z#y!y>$@p!z#,!#u2+!z#%!#u2:S!#u2%Y!z#$[!z#~!z#@!#u2+!z#~!z#G!#u2O!z#Y!#u2-!z#~!z#y!y>$A<!z#,!#u2+!z#%!#u2:S!#u2%!s4$Ed!z#~!z#?!#u2,!z#~!z#H!#u2N!z#Z!#u2,!z#~!z#y!u;$AW!z#,!#u2+!z#%!#u2:S!#u2%[!z#$m!z#~!z#@!#u2+!z#~!z#H!#u2N!z#Z!#u2,!z#~!z#y!y>$Ar!z#,!#u2+!z#%!#u2:S!#u2%\!z#$v!z#~!z#@!#u2+!z#~!z#G!#u2O!z#Y!#u2-!z#~!z#y!y>$B>!z#+!#u2,!z#$!#u2;S!#u2%]Q!#u2$!z#~!z#>!#u2,!z#~!z#H!#u2N!z#Z!#u2,!z#~!z#y!y>$BX!z#,!#u2+!z#%!#u2:S!#u2%^!z#$!#f/~!#f/>!#u2,!z#~!z#G!#u2O!z#Y!#u2-!z#~!z#y!y>$Bj!z#+!#u20uQG7!#u2,!+?/%!#u23!s>'!#u22!s>'!#u22!s>+!#u21!s>+!#u21!s>'!#u22!s>+!#u21!s>+!#u21!s>'!#u2%<QFKQ!3xU$!s>%!#tr~!#tr,\Q?\!#tr~xQ?cQ9C!-D>O!th%sQ?s!#tr~!#trqSQGTO8!s-%!#mq<n!#mq%_Q!#mq%\!#5i~!#5i8i!#mq/\!#5i~!#5i>!#tE$!#mqOc!#5iTt!#mq/s!#5i~!#5iv!31~$:!wm&!#mq/!z#%!#mq:n!#mq%`Q!#mq%!z#~!z#=!#mq-!z#~!z#F!#mqP!z#Y!#mq,!z#~!z#y!y>$@U!z#,!#mq+!z#%!#mq:n!#mq%aQ!#mq%!z#~!z#>!#mq,!z#~!z#G!#mqO!z#Y!#mq,!z#~!z#y!y>$@p!z#,!#mq+!z#%!#mq:n!#mq%bQ!#mq%!z#~!z#>!#mq,!z#~!z#F!#mqP!z#X!#mq-!z#~!z#y!y>$A<!z#,!#mq+!z#%!#mq:n!#mq%cQ!#mq%!z#~!z#=!#mq-!z#~!z#G!#mqO!z#Y!#mq,!z#~!z#y!y>$AW!z#,!#mq+!z#%!#mq:n!#mq%!'^<$m!z#~!z#@!#mq,!z#~!z#G!#mqO!z#Y!#mq,!z#~!z#y!y>$Ar!z#,!#mq+!z#%!#mq:n!#mq%eQ!#mq%!z#~!z#>!#mq,!z#~!z#F!#mqP!z#X!#mq-!z#~!z#y!y>$B>!z#+!#mq,!z#$!#mq;n!#mq%fQ!#mq%!z#~!z#=!#mq-!z#~!z#G!#mqO!z#Y!#mq,!z#~!z#y!y>$BX!z#,!#mq+!z#%!#mq:n!#mq%gQ!#mq%!z#~!z#=!#mq-!z#~!z#F!#mqP!z#X!#mq-!z#~!z#y!y>$Bj!z#+!#mq0vQG6!#mq,!,,`%!#mq3!s>'!#mq2!s>'!#mq2!s>+!#mq1!s>+!#mq1!s>'!#mq2!s>+!#mq1!s>+!#mq$<QFNQ!4B|$!s>%!#mY~!#mY,wQ?w!#mY~xQ?~Q9C!-{dO!th$@?Q@?!#mY~!#mYqYQGZO8!s-%!#fX;@:!#fX%hQ!#fX%w!#5Q~!#5Q7@5!#fX/w!#5Q~!#5Q=!#m+$!#fXP~!#5QS@@!#fX-@?!#5Q~!#5Qv!3s0$U!wm&!#fX/!z#%!#fX9@:!#fX%iQ!#fX%!z#~!z#>!#fX,!z#~!z#G!#fXO!z#Y!#fX+!z#~!z#z!y>$@p!z#,!#fX+!z#%!#fX9@:!#fX%!+%A$[!z#~!z#@!#fX,!z#~!z#F!#fXP!z#X!#fX,!z#~!z#z!2lf$<!z#,!#fX+!z#%!#fX9@:!#fX%kQ!#fX%!z#~!z#=!#fX-!z#~!z#G!#fXO!z#Y!#fX+!z#~!z#z!y>$AW!z#,!#fX+!z#%!#fX9@:!#fX%lQ!#fX%!z#~!z#>!#fX,!z#~!z#G!#fXO!z#Y!#fX+!z#~!z#z!y>$Ar!z#,!#fX+!z#%!#fX9@:!#fX%mQ!#fX%!z#~!z#>!#fX,!z#~!z#F!#fXP!z#X!#fX,!z#~!z#z!1Wp$>!z#+!#fX,!z#$!#fX:@:!#fX%nQ!#fX%!z#~!z#=!#fX-!z#~!z#G!#fXO!z#Y!#fX+!z#~!z#z!y>$BX!z#,!#fX+!z#%!#fX9@:!#fX%oQ!#fX%!z#~!z#=!#fX-!z#~!z#F!#fXP!z#X!#fX,!z#~!z#z!y>$Bj!z#+!#fX0wQG5!#fX+!,lx&!#fX2!s>+!#fX1!s>+!#fX1!s>,!#fX0!s>,!#fX0!s>+!#fX1!s>,!#fX$<QFQQ!4^2$!s>%!#f@~!#f@+!t@$!#f@~xQ@JQ9C!/SLO!th%ZQ@Z!#f@~!#f@q_QG`O8!s-%!#_?<U!#_?%!+L-$RQ@C!#59~!#598P!#_?-!tO%!#59~!#59:R!#_?S!yZ+!#59M[!#_?/Z!#59~!#59v!y>$@p!wm&!#_?/!z#%!#_?:U!#_?%q!z#$[!z#~!z#@!#_?+!z#~!z#G!#_?O!z#Y!#_?-!z#~!z#y!-u&$<!z#,!#_?+!z#%!#_?:U!#_?%r!z#$d!z#~!z#?!#_?,!z#~!z#H!#_?N!z#Z!#_?,!z#~!z#y!y>$AW!z#,!#_?+!z#%!#_?:U!#_?%s!z#$m!z#~!z#@!#_?+!z#~!z#H!#_?N!z#Z!#_?,!z#~!z#y!y>$Ar!z#,!#_?+!z#%!#_?:U!#_?%t!z#$v!z#~!z#@!#_?+!z#~!z#G!#_?O!z#Y!#_?-!z#~!z#y!y>$B>!z#+!#_?,!z#$!#_?;U!#_?%uQ!#_?$!z#~!z#>!#_?,!z#~!z#H!#_?N!z#Z!#_?,!z#~!z#y!y>$BX!z#,!#_?+!z#%!#_?:U!#_?%v!z#$7!z#~!z#?!#_?,!z#~!z#G!#_?O!z#Y!#_?-!z#~!z#y!y>$Bj!z#+!#_?0xQG4!#_?,!-Lw%!#_?3!s>'!#_?2!s>'!#_?2!s>+!#_?1!s>+!#_?1!s>'!#_?%<QFTQ!4r#$!s>%!#_#~!#_#,^Q@^!#_#~xQ@eQ9C!/{NO!th%uQ@u!#_#~!#_#qeQGfO8!s-%!#W~<p!#W~%wQ!#W~%^!#4y~!#4y8k!#W~/^!#4y~!#4y>m!#W~Te!#4yTv!#W~/u!#4y~!#4yv!y>$A!,?T$!#W~1!z#%!#W~:p!#W~%xQ!#W~%!z#~!z#=!#W~-!z#~!z#G!#W~O!z#Y!#W~,!z#~!z#y!/SB$W!z#,!#W~+!z#%!#W~:p!#W~%yQ!#W~%!z#~!z#>!#W~,!z#~!z#G!#W~O!z#Y!#W~,!z#~!z#y!y>$Ar!z#,!#W~+!z#%!#W~:p!#W~%zQ!#W~%!z#~!z#>!#W~,!z#~!z#F!#W~P!z#X!#W~-!z#~!z#y!y>$B>!z#+!#W~,!z#$!#W~;p!#W~%{Q!#W~%!z#~!z#=!#W~-!z#~!z#G!#W~O!z#Y!#W~,!z#~!z#y!y>$BX!z#,!#W~+!z#%!#W~:p!#W~%|Q!#W~%!z#~!z#=!#W~-!z#~!z#F!#W~P!z#X!#W~-!z#~!z#y!y>$Bj!z#+!#W~0yQG3!#W~,!-}]%!#W~3!s>'!#W~2!s>'!#W~2!s>+!#W~1!s>+!#W~$<QFWQ!4~[$!s>%!#Wf~!#Wf,yQ@!-xt~1xQA1Q9C!0CjO!th$AAQAA!#Wf~!#WfqkQGlO8!s-%!#Pe;A!,Lp$SH}Q!#Pe%!+l^~!+l^8A7!#Pe/!+l^~!+l^>!#W9$!#PeO!yZ+!#4aLAB!#Pe-AA!#4a~!#4av!y>$AW!wm&!#Pe/!z#%!#Pe9A!,EF$SH~Q!#Pe%!z#~!z#>!#Pe,!z#~!z#G!#PeN!z#Z!#Pe+!z#~!z#z!y>$Ar!z#,!#Pe+!z#%!#Pe9A!,=t$SI0Q!#Pe%!z#~!z#>!#Pe,!z#~!z#F!#PeO!z#Y!#Pe,!z#~!z#y!y>%B>!z#+!#Pe,!z#$!#Pe:A!,6J$SI1Q!#Pe%!z#~!z#=!#Pe-!z#~!z#G!#PeN!z#Z!#Pe+!z#~!z#z!y>$BX!z#,!#Pe+!z#%!#Pe9A!,/6$SI!uq$F7!z#~!z#?!#Pe-!z#~!z#F!#PeO!z#Y!#Pe,!z#~!z#z!u0%j!z#+!#Pe0zQG2!#Pe+!/O&&!#Pe2!s>+!#Pe1!s>+!#Pe1!s>,!#Pe$<QFZQ!5'v$!s>%!#PM~!#PM+!t@$!#PM~xQALQ9C!0\HO!th%\QA\!#PM~!#PMqqQGrO8!s-%!#IL<W!#IL$I!,Zm$!0`h$!#4I~!#4I6R!#IL-!tO%!#4I~!#4I:T!#ILTL!#4IT]!#IL/\!#4I~!#4Iv!y>$Ar!wm&!#IL/!z#%!#IL:W!#IL%!,f8&!z#~!z#?!#IL+!z#~!z#G!#ILP!z#X!#IL-!z#~!z#y!y>$B>!z#+!#IL,!z#$!#IL;W!#IL%5Q!#IL$!z#~!z#>!#IL,!z#~!z#H!#ILO!z#Y!#IL,!z#~!z#y!y>$BX!z#,!#IL+!z#%!#IL:W!#IL%6!z#$7!z#~!z#?!#IL,!z#~!z#G!#ILP!z#X!#IL-!z#~!z#y!y>$Bj!z#+!#IL0{QG1!#IL,!/q6%!#IL3!s>'!#IL2!s>'!#IL%<QF]QA!s>-!#I4~!#I4,`QA`!#I4~xQAgQ9C!0m@O!th%wQAw!#I4~!#I4qwQGxO8!s-%!#B3<r!#B3%7Q!#B3%`!#41~!#418m!#B3/`!#41~!#41>o!#B3Tg!#41Tx!#B3/w!#41~!#41v!y>$B>!wm&!#B3/!z#$!#B3;r!#B3%8Q!#B3%!z#~!z#=!#B3-!z#~!z#G!#B3O!z#Y!#B3,!z#~!z#y!y>$BX!z#,!#B3+!z#%!#B3:r!#B3%!,|R$7!z#~!z#?!#B3-!z#~!z#F!#B3P!z#X!#B3-!z#~!z#y!,|R$j!z#+!#B30|QG0!#B3,!04%%!#B33!s>'!#B3%<QF`Q!4xa$!s>%!#As~!#As,{QA{!#As~xQB3Q9C!0vRO!th$BCQBC!#As~!#Asq}QG~O8!s-%!#:r;B>!#:r%:!#:r&{!#3q~!#3q7B9!#:r/{!#3q~!#3q=!#AF$!#:rOB!,{0TBD!#:r-BC!#3q~!#3qv:!#:r&{!#:r3!z#%!#:r9B>!#:r%;!#:r&!z#~!z#=!#:r-!z#~!z#F!#:rO!z#Y!#:r,!z#~!z#z;!#:r&{!#:r6}QF~!#:r+!0G[&!#:r&<QFcQ!4h<$!s>%!#:Z~!#:Z+!t@$!#:Z~!x}$9C!0w~O!th%]QB]!#:Zl!-6j~12EQH4QH5O8!s-%!#3Y<X!#3Y%<!#3Y%BG!#3Y~!#3Y8S!#3Y-!tO%!#3Y~!#3Y:U!#3YTM!#3YT^!#3Y/]!#3Y~!#3Yv<!#3Y%!wm%!#3Y-G<QFf!0pl$!0Sn,!#3=~!#3=,!0r3$!#3=~Q;8Q9C!0r0O!th$!0r3$!#3=~!#3=p:QH;!4T_$!s$9QFjeSI!#98$kQFnQ!>Mh'1!4Wl$!0hU&!32-$SI>!<^P9fQ!<]z$I?QBd!sA5OO2SI@Q1G!>#%&CAO2O1SIA!sR5RO2SIBQ1GQ6]O1SIC!sI5UO2SIDQ1GQ86O1SIE!sI5YO2SIF!3R7%!sE5[O2SIG!t3$YO1SIH!sI5]O2SIIQ1GQCHO1SIJO3!sF0_O2SIK!sF$IO1SIL!3yS&O!0kW04SIMQ:!<b?+fP!vj&N!vj-SIO!tN0P!vm&P!vm$SIQ!sD3!vp$RQIAO3SIS!sD3!vb$TQICO3SIU!sD3!v]$VQIEO3SIW!sD3!vX$XQ1G!>Ia$IYO3SIZ!sL3!v_$[QIHO3SI\!sD3!vZ$]QIJO3SI^!sA0!vU$_QILO3SI`O2SIaO2SIbO2SIcO2SIdO2SIeO2SIfO2g04;eSIgQ1=Q!vO$!3ds+^!3ds-Ihg04<CSIiQC!3k0'1!w#+fLQ2JO1SIjQ4s!tZ$!w@'2SIkO6QIOQ!<e<+1S!<e;0!wm,!x?$ZQIk!uI'!sT+!sI+eQI!3P_$Ili2v1!~1%vQ:|QIQQIfQ!uB&P!uB&IhQ!u&&H!u&&BdfLQ2!z1$!4fN$=QB!v2$nO6QIQ!tv&Bd!tp/Bd!tj,n!tj&Bd!s=$eQI?!t^%o!tY-SQIe!tY'R!tY4!1,u$1QIAfLQ2OO1SIp!tY&IAO2SIqO6QIS!tY&IA!tY/IA!tY,!#7w$!sH$IA!tY$@!tY%r!tY-UQId!tY'T!tY4R!x8+Q2EQ1xQ7`Q6SQ3d!#:2'C5!54o%!4T%'!?8M<O1SIsfLQ2RO1SIt!uJ'sO2SIu!>JU%!tU$IsO3SIv!uX's!uX0C!uX+!#B2~!#B2&?!>K2-1!}D$w!s?6!ur&3SIx!sD6!}?$y!s?56DO3SIz!sX6qO3SI{!s<3NO3SI|O2SI}O2SI~O2SJ0O2SJ1O2SJ!#Cpb!4lgQ<Q!<Ai/!#DV99D!#DpW!<md$!>|{+!sj]!;vU'!sj^6F!tVfj!#G4G!uo&!#g[+!s$+!5&wE!505$;tO2Q5ZQ9F!yo+f!:?K'O3!s;0J!s616D!sF2q!#<e%!s3$N!#<R-!0wO,9f0!0x9'+02PO!=;]~!=;]_SJ3QJ!v;$IwQJ1!#3x&s!#=B$J4f0QIw!#Be%1Y!#EP&=!#5V4f0!#5PQ!si,6Xf0!?GM@O1O3i2w!vp&B012wSJ5!#<&'!sn+!tq$!soB2!w`'f0O6i2x1E!sw$xf0O1QJ1!v%$xQJ0Q!us%x!us'!sx&!tE9!t='!tJO!tE/0!tE$yQI~!tE&y!tE'J!t@:J!t;\I~!t;$zQI}!t;&z!t;&6D!t;96D!t;]}!t;${QI|!t;&{!uP'q!uP:q!t;]|!t&'N!t&:N!t&[!#Rf,211000!s'$!}h&!sF~!sFC212xQIBf0O6SJ!#5[$!#@U$WQIc!#@U&V!#@U3U!#B0&EfLQ2UO1SJ7!#?d&EO2SJ8O6QIW!#?V&E!#?V/E!#?V'J8!#37&E!s=$eQID!tY%9!tY-ZQIb!tY'X!tY4Y!#B0+!>c5$:ZO2SJ:O1SJ;fLQ2YO1SJ<!tl&J;O2!#AO+XQJ;O3!tt&J;!tt0Y!tt+!=,[0QJ:Q4iQ;6!yB&:ZQ7!#b_~!#b_-:ZQ4i!#VH~xQ:\Q9CQ!>tN,!#VHH3df0Q8xO2Q7}!#VO&Q!>AT~!>ATaJ:g04=M!yF%!x+~!x+&!?FX$]O2SJ!0{ED!x%3!5?hR6!6SjFJ=!5?h~!5?ha!wV%!>%9$!6=g$!#>P'SJ>O!@Ud,J!;^Q%!@dI'J>O2SJ?!#B,&SJ@!s/%!>%N/J>!@Uo?!se,!{/$5!y0~1LQ1Mg04>aSJAQJ?O1!=qD-J?O!#h>EfF!@Vm$J@Q!#KVW!=qN`g04?>Q1xQ7iO2Q!=qXR!?&N'!#H^H!=qX'JAQ1WO1!=q]-1W!#Gl4!</9/54!#Gn/k!zC-!#i<~!#i<L!=G@26!?kZ%=QJ;QIYO3eQIF!#?>$!#;c'\QIa!#;c&[!#;c3[!#Vm5!@O;-!#VX>JBfLQ2[O1SJC!#<+&BO2SJD!#</+[QJBO3SJE!#<2&B!#<2/H!#>$+!#JE6JB!#_W$JF!#JEF!>id&!#J0K!?kW>!#^<'wSJG!#J#9!sfB!#H[;!#Iz-F!#Iz7G!#Iz>!tE[!#Iz-F!#Iz2G!#Iz9!t;Z!#Iz/F!#Iz2G!#Iz9!t;[!#Iz-F!#Iz2G!#Iz9!t;[!#Iz-G!#Iz9!t&Y!#<,,!#Hr@!sF~!sF7!#Iz$G!#HG$H!#3b,^QI`!#3b&]!#3b3]!#Iz&JfLQ2]O1SJI!#Iz&JO2SJJO6QI^!#Iz&J!~x0J!~x,J!#3S&J!s=$eQII!tY%!@cH$v!tP'_!tP4_!tP'LfLQ2_O1SJL!tP'LO2SJMO6QI`!tP'L!tP0L!tP,M!tP'L!s=$eQIK!tP%!#7[$v!#sm34jfZO6QFkeQ:|QFlQFm!1SJ$fJf1g04?af1Q2aQ2aQ5Bf0O5O2i2y2Hr!t@$!>\{$0g04A2SJO!1SU,f!$-_%!s;0c!$BP%!s;0`!$]Z%!s;0]!%#}%!s;0Z!%Qa%!s;0W!&&^%!s;0T!&bt%!s;0Q!'JK%!s;0N!+9;%!s;0K!,/D%!s;0H!-+f%!s;0E!/1I%!s;0B!1MW$!s;/!1M[+FAg04BF!s@+O2QG>Q!$+a-1MQDa!/@B-G@!/KE&AO2SJP!/KE&@O2SJQO6g04CXSJRQ2mQ2lQ2nQ=yQ3eQJPO1QD_QD^e!t/69N!$,W~!$,W/1MQ><!t?$!#OV~!/<n%!=U`M!/<<$;!$+I~!$+Ip1MQ>D!vg$eQJPQJQO6O7O9QGAQGEQ!xp/>ZQ3eQGCO1QDjQDi!xp5k!xp~!xp8g!xp~!xp&i!xpVr!xp~!xpyl!xp&!1?O&!xp$GQGK!xp1u!xp$IO1QDsQDr!xp5t!xp~!xp7?3!xp~!xp%!,FG%!xpP?>!xp~!xpx?8!xp'!/80%!xp$MQGQ!xp0?A!xp$OO1QD|QD{!xp5}!xp~!xp8N!xp~!xp&P!xpVY!xp~!xpyS!xp'!-9T%!xp$SQGW!xp1\!xp$UO1QE6QE5!0We47!xp~!xp8i!xp~!xp&k!xpVt!xp~!xpyn!xp'!,B9%!xp$YQG]!xp1w!xp$[O1QE?QE>!xp5@!xp~!xp7@5!xp~!xp%!'3D%!xpP@@!xp~!xpx@:!xp'!+R7%!xp$_QGc!xp0@C!xp$aO1QEHQE!0cI5I!xp~!xp8P!xp~!xp&R!xpV[!xp~!xpyU!xp'!'iN%!xp$eQGi!xp1^!xp$gO1QEQQEP!0i;6!xp~!xp7k!xp~!xp&m!xpVv!xp~!xpyp!xp'!'/~%!xp$kQGo!xp1y!xp$mO1QEZQEY!xp5[!xp~!xp7A7!xp~!xp%!%ar%!xpPAB!xp~!xpxA<!xp'!&Uo%!xp$qQGu!xp0AE!xp$sO1QEcQEb!xp5d!xp~!xp8R!xp~!xp&T!xpV]!xp~!xpyW!xp'!&&y%!xp$wQG{!xp1`!xp$yO1QElQEk!xp5m!xp~!xp8m!xp~!xp&o!xpVx!xp~!xpyr!xp'!%_D%!xp$}QH2!xp1{Q3eQH0O1QEuQEt!xp5v!xp~!xp7B9!xp~!xp%!$yy%!xpPBD!xp~!xpxB>!xp&!%C$&7O9!%/0%!xp/BG!xp$6O1QE~QE}!xp4F0!xp~!xp8S!xp~!xp&U!xpV^!xp~!xpyX!xp'!%,}%!xp$:QH<!xp02mQ3eQF8O1QF6QF!#[X4F!#[X~!#[X6BG!xp~!xp&M!xpV!#>F~!#>FwBj!xp&!$x;&7O9O4SJS!#~/-i2z3HD!t4%zi2{4HDT!t`%{!s:%!s2ki2|3Hms!s3$|!s+$J!s2%i2}4__r!>dz$}!vK$|i2~4Hinv!s4$~!vY'11!vY5012Ji303HfrpB0130!sSE12HR!sR$1!sRC!s+$2!x$+!sL-123000i321epB2132i334Hsok!s4$3i343Hfb!s3$4i353Hv!s3%5i365Hpin!v#$36i374Hsc!y^$37i384Hsc!wF$38i393EMB!s3$9i3:1T!u+$:f0O1Q7_Q7\!?Is-iO2Q!@J|$!s;1SJTQ7zQ7xO3Q7xQ!@JS$!s:%!$Kf$!@HN'!?Jj/!@HN4!?/G+3f1!sh$!$5+$!?N2/^O2SJU!|A$?Q1!@IJ/!$,k%4SJV!sa&!s^,J!:Yr~!:Yr$!?RL,:Ai3;2H!t^$3;!}[%!}U2!$M{~12EQJU!?Q30!@KA~!@KA+!?Qa3!&`lH!?FM%!#579!v`~!v`>!@EK&!yu,1Q7v!s5/!$9V%J!|=%!$<s&7cQ!z>+4i!z7~!z7,!|t%!@FU-!$WMG!#:~5!?DvE|!$Kw'!$pq:!#;_>5iQ58!$X1,!7-/G7mQ9C!?EQ-!6^@PMQ!@E5$Q1Mf2Q!@M-$!vQ$2if2Q1NO2f!5y?-!s+%!6^R'f!@EL9fK!Az#&!y^-!zz~!zzOQ7cQ!@Vp~!@Vp/!@VUE7oQ7tQ!?h-/!~J~!~JZ7uQ7w!~2/n200212Z!tF%!$C=,i3<2b!#<2$!AD7$!$sj%Q4j!}:/SJWeQJW!?BS,!@CO'!>mN'!>m`'!>mr'!@@m,2bQ8uQ!@@;&JXQ9=O3SJYO3SJZO3SJ[O3SJ\O3SJ]Q!@631J\Q!@5]1J[Q!@$[1JZQ!?h81JYQ!?S@-!tA$Q!$eB'!|[%!=R;+0!#I+%!>~6~!>~6%!@cD-:Z!#I3H!#56W!#4l@!>A]$!@3T&7g!<'b'!7<$I!>Ls$Q!sf&:[!<+J+!#5$Pf0!#4v%Mf1Q3df2Q8x!$Yx2!#4m+!>cK+!x%+!<kX~!<kXb:^Q!?Le$!xc0^O2eQ1MQ:aQ:`O!>yO4JXO4eQ!>y80Q!>y3:J]O3O4SJ^eQJ^Q!>y-$!>xuXJXQ!>x61J_!>x66J_O4SJ`eQJ`Q!>lN$!==k$!=2g$BsQBrQ!6iq+!6FW%!6hd:2bQ!6hF'JaQ!6fqMQB{Q!6fd9!6fW4!6fO'!6fG'!6f?'!6f7'!6f/4!6f#'!6eg'!6eZ'!6eR'!6eJ'!6eB'!6e:'!6e2'!6e&'!6dz'!6dr'!6dj'!6d/&Q!6ce&Q!6cU'8sQ!6a3WJbQ!6\S$CPQCRQ!6Nu$CXO9SJcQJ_Q4sQ!6Kk3!s@$O4SJd!#?B$C[Q!6Kf1!wl%!6KH/Jd!6KH$Q!6G^<QCfQCgQChQJcO1SJe!6GA7QCjQCkQJeO!6G,'JfQ!6Fe3!6=j0gQJc!6?d+!6FE6QCq!tE&g!5~Q&!6F;&QCt!sA&hO!6F6HCvQ!u40JfQ!6EdC!to/!6EI7!tg-!6EI&!t_:Q!6CT0C|!t\5!6C3B!t\/!6C37!t\-|!t\;!tN'~QJe!6Bx,JfQ!6BaC!tN-!6BF8!tN-~!tN9Q!6@Q&D5QJe!6@>,JfQ!6@&@D7!tN0!6?o7!tN,!6?o'!tN3!t<,!6?R?D9!t<0!6>|7!t<-9!t<7Q!6=2&JfQ!6<m@D>!t<0!6<Z7!t<->!t<8!sz3?!sz0!6<+7!sz-?!sz5Q!6::3DC!sz0!6:#4DD!sz/D!sz7TQDPQDUQDVQDWQDXQDYQ!5mZ+QDcQDeQDlQDnQDuQDwQD~QE1QE8QE:QEAQECQEJQELQESQEUQE\QE^QEeQEgQEnQEpQEwQEyQF1QF3QF:QF<Q!3AX$!3?q,F?Q!36k$FhQ!33r;!%U_4!#>I+!%Qz$!%Q\$!%QD$!%Q+$!%Pl$!%PT-!%-1$!#Ta,SJiO3SJjQIbO2SJkO2SJlO2SJmO2SJnO2Q!%OF1!$cw$Jb!%O-4QIjQ!%Nn&IlpB!%Mq,Jn!%Mq8Jb!%Mq-QImQ!%M_&!%M#1Jm!%M#8Jb!%M#-QIpQ!%Lm&!%L51Jl!%L58Jb!%L5+IsQItQIuO6QIvQ!%3G1Jk!%3G8Jb!%3G-QJ7Q!%35&!%2U-!w#$!%2U8Jb!%2U+JiQ!%2;+iO2SJoO6QJjQ!$u#%i!$g[-Ji!$g[+o!$ts&i!s=$!$wAOJb!$wA+JBQJCQJDO6QJEQ!$kFIJb!$kF-QJIQ!$k4&!$jT@Jb!$jT-QJLQ!$jB&!$ibF!#js0!sV$!#jXk!s24!#j]/!s+$!#jU%!s+$~!#iLF!#jFDp!#j@gpB21!AJ-$!AHQ$!AJK$!AHF$!AJh$!AH;$!AH0$39p!#iX'!#U5-!%<H3!#U/&i3=3A0!sn%=i3>3A0!#ji$>i3?3Ww!#k+$?i3@2C!t0%@i3A2C!sk%A!s+%i3B3C8!s9%Bi3C3C2!tt%Ci3D3U!#OP$3Di3E3U!#Oc$3Ei3F3U2!u=%Fi3G3U!sZ&Gi3H3U2!uc%Hi3I3U2!uv%Ii3J3U!BWt$3Ji3K3U!BVN$3Ki3L3U!Bgc$3Li3M3U!BfU$3Mi3N2U!s?%Ni3O2U!s>%Oi3P2U!sq%!#O4$!1++$@i3Q2UW!s>$Qi3R3UPV!s3$Ri3S3UHD!s3$Si3T2UI!s2$Ti3U4UPV!tr%Ui3V4UHD!s4%Vi3W2UO!s2$Wi3X4UPB!tB%Xi3Y4UST!t\%Yi3Z4UST!sB%Zi3[3US!s3%[i3\3US!sN%\i3]3MZm!s3$]!s+$:i3^3MH!s9%^!s9'_3MP!s9%_!s9'`3MW!s9%`!s9'a3_H!yG%ai3b3HG!#r4$bi3c3_H8!s3$c!zY7!{#-@i3d3_H7!sS$d!sSEe3_H6!sS$e!sSEf3_H5!sS$f!sSC!#Tr1!ss6g3_H4!ss$g!sSEh3_!#oE%h!sSEi3_!ATD$3i!sSEj3_!B_S$3j!uwEk3_!Bxx$3k!sSEl2_H!sR$l!sR?!{K%m3Hfl!xv$mi3n4ROD!{l$3ni3o4RODS!s4$o!s:%!s2%i3p3HIN!t0$pi3q4HOU!#vO$q!ulEr5Hstrm!sU$r!uAEs3HPB!sS$s!sSEt3HHD!sS$t!sSEu3HPV!sS$u!sSEv2HW!sR$v!sREw2HS!sR$w!sREx3Hsp!sS$x!sS=i3y2RF!wB$yi3z2Ch!s2$zi3{2Cp!s2${i3|2Cw!s2$|i3}3Hol!s}$}i3~3Hao!s3$~!weD404EoutpB0140!sTE13Ein!sS$1!ubD422Lh!sR$2!sRE32L!v5$43!sRE42Lw!sR$4!{TD454HGOTpB2145i463HR!s3%6i472HC!sm$!#4p$hi482MF!s8$8!tSCp!~Q1!sL?!~JE493HR!tY%9!sSC!wiCp!#380!sL?l!x]E:2Zs!tf$:!sxHz!v/H{!sLH|!xJC!v{%i4;2MP!tr$;!w/E<2M!}`$4<!tRH!#6xD4=3Hpb!sy$=!syHl!syE>3Har!sy$>!sSE?3Hsc!sS$!Bqq'1!{s<@4El!@YX$4@i4A3Eh!s3%A!xxEB3Ew!sS%B!sS=i4C3HS3!sM$Ci4D3HRZ!s3$D!t/EE2HB!sR$E!u>+0!u>;F3HDI!}}$Fi4G3Hai!s`$Gi4H4Hp!uX&Hi4I2P1!s2$Ii4J2P2!s2$Ji4K3P1!s?%Ki4L3P1!tT$4Li4M4reg!sf%Mo").
Qed.

(* ------------------------------------------------------------------ *)
(* the epilogue: +0x734 -> ra                                          *)
(* ------------------------------------------------------------------ *)

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> FRMS m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 10 = getr regs 10
    /\ (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & _) P1 P2. open_di HDI.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret. rewrite P1 in C1.
  pose proof NZF_rng. pose proof F4_rng. pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  run_open_gen ([(2, EVar 33%nat)]) 20%nat NoDirs
    [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48);
     RVal (EVar 49); RVal (EVar 50); RVal (EVar 51)]
    NoPins [(39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64);
            (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64)]
    [bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19);
     bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24);
     bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 27)] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-EPI" g; fail end.
  rewrite (symex_ret ra Hret), zw_u in Hms.
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply FillWin6D_free.reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]; first [rewrite P1; reg1 HR Hfr | reg1 HR Hfr].
Qed.

End Walk.
End FXG.
