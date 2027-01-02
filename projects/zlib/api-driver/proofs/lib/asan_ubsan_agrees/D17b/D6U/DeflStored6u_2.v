(*                SPEED edition (             ,           ) of this       text: proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): its line-leading runs leave symex's five side-condition asserts open, each closed in its own sentence (last goal first) by symex's own tactic and run_gen's tail, the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the loop body after the
   header block: +0x15c (LEN / NLEN into pending_buf, then flush_pending), +0x224 / +0x284 (the copy from the window),
   +0x2e8 / +0x308 (read_buf into next_out). Kit from DeflStored6u_1 (                  ). *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6u_2 () := KReplay.lz_vm "#%KQC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C!tR[4D17b3D6U9DeflKit6u2DI!sue>DeflStored6u_1?DSTORED_FRAME6u!t/t<!t/,!t+v5HREGS!xy25Logic2eq00C8!xq[PropExec4getrK!zMD!{b>1Z!{[/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2le!uT@1!s`>t!sB<3powC!}Xx:ds_pending!tL=mul!tLy>ds_lit_bufsize!x%_7BitsLib2BR!|He6Segs6u8s6u_segs!#4HoFd!supRZ!wby9ds_wind!z8{7ds_prev!t+}head!t+}strm!w@~_!{w$!t-x<ds_hash!t1$!#8^9x00I!#8^Z6CatSim6msteps!#9Ogmkst!~5l7s6u_ro!x+m>Ref!#<Z+24hdr4!#4z^8DSLayout6p!y}$!#CE;4bool00!t:_9!#;9$Tac6reg_inK!t;<list!#=53!sF31K!t{A2!#83f6BR_out!w&h;dsl_scalars!swh:dsl_arrays!yxl9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#Ai&_bufC!#DT7notK!#N3B2!vDf5cell!xyi8p!#>-%!u/<3na!~_?!sE$1!{Zl6ZIface7arr_len!s~xget!#7Ojprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#<}e<DeflBlkApi6u:zsl_outA!#RXf!#GE+6RZmisc!syo3CST!usr5rod!unq3GDo!#O7<sub!#4e75proj1!tVe:TreesRod6uAtrees_rod_clear!u]g!vZ0;got6u!t'%!uK=2!#3Er3arr!#Hmx8cs!|p&!x-<add!sC<6of_natC!#9t;length!u2y:cs_out_!#O>{<cs_avail_out!x]86eq_in!#Sjo<region_fact!#6Eh6zp!#F?c!sr'5zp_in!sq`!}e'@!#BR$!}d$apart!~ip3!#c\g!sw-9trod_ok6u!{t34Znat5Nat2Z9is_nonne!#]w<>pow_po!sN'I!#b_<!#a/<:pow!t6'!#3qq6wrap3!#4pl:!|_&Blk3MIN!}_yC!#b7+_buf_size!#fX72eq01!#R@;:comparison!wC>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!uY$!#oz=!#Q~$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#WX=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#XxA1!sxA=!sx0C!zN<4find!vDE!vgF7!#ab8or!#\p`!#9t'5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@DeflSlow6_1_free6wf_lbs!#3l?3!sD@!|SF5!u&k2!u&$4hide!syq6hidd!#U3]!#C459dsh_flush!s|o8!#AQ%i!|x6;ZifyClasses;rew_iff_rev!#Ev2Peano2lt!siB5mkrelI!#Y]?0!#A$=6inj_lt!#6?H5!#JG;3fs!#H0,5Lists7ListDef3nth!#9m<prod!~r^!y?+!#OI%!y?$3ZRFK!t@A1!uA=snd!#~y@;bv_unsigned!#QWq6zrh_S8!#No<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!#ZD<eqb!#?h^!$3S,6szwrap!#Nhx;!#YI'inC<!v@c!$9'023FXG4Walk7NZF_rng!t0}6F4!t/$!xSd4DS6u@ds6u!#rF/!x9^!#qc%4cell!tnj<!tn/!szj9!sz$strm!#Sp<add_0_r!t@e!#B9,apart_ij!#AN59SatDivModCZ_mod!#YY%!#Y`&!|m_FillWinMem5!#^&$!#@>o:zr_!#am$sK!#A{96Forall02I!yq_!#3+$8sidecond!#NJ`!st+c_deno!#c#_!$,0+3mkE!#Bz<app!t5i6NoVa!#{S]!#Nf73dfF!#6vx?ds_dyn_ltree_fc!t4~yn_d!t4'!x@iF0'K!zto5K!#;ph4e!#[9$!tjo1K!$U1?5Instr;branch_!uDv;!stp3!stp!$NJ@3!vXT1!tlp8!stp=!ylp3!stf6!#9X$01!#@'e<cell_read_a!#vX88!#vX$_r!#VXH!$Qa<9mod_small!#XXA9and_morph!sOB6eq_if!$6J88!#Z+$f!t;C6mkapp2!sLB3in!#@668ZifyInst7Inj_Z_Z!#[&Dapp!vg6!#nn:2!w;D5Psatz06!sOK2!tLN1!$HRd3rdn!#L}i2ed!$;cC1!$ef:?!s<26BvBase=bytes_le_to_Z!zy<4lxor!#OY<ltb!#mdE!#jg85Fals!#yY>6ltb_ge!sFA!#a-7!tO36!#EiB1!#Dse9scs!#Dtn=!tj%_of_rev!#yB73and!u2a!t=,7pins_okI!#99n0!#kzD4!}vK5!sOK7!},kvv!vyi8vb_goal!$LNl;LmatchModel8wb_range!t+yp!t+'!vsi3vf!zoj8f!vt'!{firg!su$I!#@5l!#QQf7flat_ok!sqf6sok_ok!#8wJ>Riscv!sE+8store!tXb!w5,>symex_!s{'I!#sA8e!#rWEe!#?aA7!#tP%!#9><to_na!#7\i8!y]&!zTj;!vE&ou!$=9f!$u814dsCu!#Hee9sym!$zQ%1!|Mgsentry00K!srm!#M~p:I!vSp!#3-f3run!z1j!vP$!ti%!%#g=N00!#yY@5bv_eq!#5Yfregs!#5Yj_reg!#9$jchang!$_Y`!st-sr_pi!$c,`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#H3d!vF+_log!#OQ[7CatExec6wbytes!#N?RZ_to_le_!sc%!#My;div!#n;oDI_st_pb!#eUyset!#sL/!t4k!$bd-set!u4y>!$HS0!u3s5wrap8!$IL9x01!xVo7DI_eqs!$Xc<6shift!#U2<4lnot!uxs:!$NY$_mo!$Z/<?!tg%_div_pow2!|%=opp!#_Z<lxor_m1_r!#}z}spb_s!|Y^!#Bw:9HREGS_via!#bw;tra!#8zg6s!$lDc!#:b+:!${Y$_sub!}W}block_start!xI}4b4_L!$#Mi;ds6u!%2:b!$'46!v$/!x-^!$^X'<zsl_next!$_R_!$I5;wsz!}e<8ltb_spec!$A\;8BoolSpec00!#ptS2C3!#F$$7tactics<f_equal_help".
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
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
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
Lemma spb_spb : forall X a b, set_pending_buf (set_pending_buf X a) b = set_pending_buf X b.
Proof. intros [] a b. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* +0x15c: put_short / put_short of len and ~len into pending_buf[pending - 4 .. pending - 1] (each store with UBSan's
   pointer-overflow checks), then flush_pending(strm), ret +0x224 (s4 := sext.w s4) *)
(* ------------------------------------------------------------------ *)

Lemma b3_blk : forall regs m1 m X len left,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 9 = zw left ->
  0 <= len < 65536 -> 0 <= left < 2 ^ 31 -> 4 <= ds_pending X <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (hdr4 X len)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x230)) : word)
    /\ getr R 18 = zw len /\ getr R 9 = zw left
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflStored6u_2 ()) [] "#8Zep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1DQ1Dg0062S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007AS1Fg008bS1Gf4f3f2O<g00:@S1H!s]%!sT$5flush!s\$f6O5g00;WS1I!tz%<1S1Jf7g00=8S1KQ!v+$=[S1L!ur$1Q!un%MO1S1NO1S1Og00>9S1Pg00>US1QQ15Q1OO2dO3O2g00?8S1Rf3O1O3Q!t4$Q1Jf8Q!t&$Q1LQ!sr%SQ1PQ!sc&S!sc&Q!s^'g00@BS1Tg00@]S1Ug00A9S1Vf5O2S1Wg00AWS1Xf!sv%2!s%@;!wF%YO1!s$,S1Z!s,%[O1S1\O2O2Q1TQ1WQ1Xf5g00B3S1]!t''!xn&^!s6$1!s%-!s?&_!s,%`O1S1aO2S1b!sw+U!sZ$!v`$cg00BPS1df8O1O2!sB$!s2$g00D1S1eg00DNS1f!w|$O1Q1cO2S1gO2O2f6Q!y'HQ1FQ1Gf;f:f9O<Q!v_$F3S1hg00G:S1i!vN41!vQ71!s/1!u`,jO1S1kO1S1l!vm1mO1S1n!s:/O1S1o!t=71Q!sO5p!tf:1Q1m!sR1O1S1qg00HL!uy=O6S1r!vF1Q1gf;f:O;!v2%I[S1s!vnM<f;g00JjS1tf:!ww$LJS1u!s2&MhS1v!s2&OFS1wf:O1O?!xn$I!~3%PdS1xf:O1Q1x!xM&O3!sG/RDS1y!sG%y!sG-IQ1DQ1f!s?%!y/'O3O2O2!|y$SgS1zQ1>!s%$zQ1B!s%$Tg00TAS1{Q1ig00UJS1|p,2fxf@!}<$<!w4-!{2+!w:/!s8+`!w7%}!wJ3!wP'~Q1PO3S20f>g00VQS21O5Q!t<'1!t<4!xM5!s5%!t/;22!t/&3f0Q21O5S24!vW&!{uN?f0g00WbS25f=f<O2!|%$Q!#5z;!t6$6!we'=Q1J!uA&!#3u'4O1S27O1!tl&8O2Q1Rg00Y?S29p,1p!u4%:O3S2;!so<3!sg+<O2!vJC!s82`O1S2=!vU9O1S2>!t$&?O3S2@!tQ9O!sJ&AO2S2BQ1Rf<!zV/!sS1S!sS&CO2S2DQ1Rf;!sS%6Q15O1S2EQ1Ig00ZKS2Fg00ZkS2G!w?$\8S2HQ2EQ2<Q!s/&8!s/&!v&,1!vs&I!v2&!sG42Q1jO1S2J!sG;k!s`>_O1S2K!sG&g00\XS2LQ2E!|[$!s$+S2M!|d$]8S2NO3S2O!u~,3f1O2S2PQ1JfBf1O2O3!#=b$i201rpB1120!}M%!s$'i211MpB0121O2i221R!s3$2O2f0Q1hQ1iQ1oQ1pQ1qQ!#4]6=f<O!yR%!#4XM?f>Q1tf=O1Q1u!s,%v!s,%wf=!#4D/Q1x!s?%!#4?5Q1y!sB%!#4:6=!#4:6!tvS@f?Q1tf>!tv%!s,$v!s,%wf>!tv4>!tv>>!tv;>!tv5Q!#6'6Q1{!wR$!#4c%DQ20fBQ21O5Q!#3sVCf0Q25fAf@!#3n&!#3Q$!~f%!}A/!}%%@!}%1!|i%?!s;$2EQ!zA+!z8%F!z8/!z37!z-'!z%/!w]NBfAQ1tf@!w]%!s,$v!s,%w!tw$!w]1A!w]>A!w];A!w]7!s{-B!s{>B!s{;B!s{3!xXGHQ20fF!xX]G!xX%EfD!xXID!xX7C!xX:J!xXW!vb'D!vb>E!vb;E!vb5!s]-F!s];F!s]1!w?GLQ20fJ!w?]K!w?%IfH!w?IH!w?7G!w?:N!w?]yfH!vD;I!vD1g00]X!#8PCKfJf=!#I=&^cS2Q!sY/fK!sR'fJO8!sK%`4S2RQ1i!sB%fJO4!s>%aDS2SfJO1!s5%baS2T!sM'p!sM,d0S2U!tY+fK!vT$g00e=S2V!sz%g00fGS2W!vo%2VfKg00gUS2X!#A,$Q1gO3!#Ph$hhS2Y!uy$A!sw&0O1g00iAS2ZQ1@O1S2[O3O1S2\Q!sP'fMf1O1Q!s?%!#<P&31x!wP$3!wP1!tP$!v21!#J4'fK!v2$Q!v,%!s=$fK!u^$Q2SfK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!|8GQQ20fO!|8]P!|8%NfM!|8IM!|87L!|8:S!|8V!wu2N!wu+M!wu/O!wu$N!wu+N!wu/O!sV$N!wu5O!wd+O!wu3O!wuAQ!wuH!tl'P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!yaGUQ20fS!ya]T!ya%RfQ!yaIQ!ya7P!ya:W!yaW!wS$R!wS$Q!wS+R!wS/!yq%R!wS5S!wB+S!wS3S!wSAU!wSF!tW$S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!y&GYQ20fW!y&]X!y&%VfU!y&IU!y&7T!y&:[!y&WSfU!w>/W!w>$V!w>5!w,,W!w>3W!w>AY!w>D!tK'!sl$fW!tK5X!t:+X!tK3X!tKAZ!tK@!xaG]Q20f[!xa]\!xa%ZfY!xaIY!xa7X!xa:_!xaW!w2$Z!w2$Y!w25[!vy+[!w23[!w2A]!w2B!t61\!s}+\!t63\!t6A^!t6>!x@GaQ20f_!x@]`!x@%^f]!x@I]!x@7\!x@:c!x@W!vu-^!vd+_!vu3_!vuAa!vu@!sh$`!sy3`!syAb!sy<!wnGeQ20fc!wn]d!wn%bfa!wnIa!wn7`!wn:g!wnWVfb!v`3c!v`Ae!v`>!sf$d!sfAf!sf:!wFGiQ20fg!wF]h!wF%ffe!wFIe!wF7d!wF:k!wFYf!vMAi!vM:fV!#[\OifhQ1tfgO1Q1u!s,%v!s,%wfg!#[\%g00icS2]Q1ifig00jlS2^!ti'!#ib$g00l:S2_g00lYS2`!s8$m8S2aQ1DQ1tfhO1O2g00nPS2b!s:/O7!w%$!t'+ohS2c!t''^Q2_!s%$!#nk$2dQ!sw&u!sc%Q!sr&u!sr8114S2e!sr-!se+v!se1v!se-g012@S2f!sj$Q!#l`&!v[&1SQ1w!sS$6!sQ%3QS2g!sQ$!sH$!sD'!#Sz$14`S2h!sA23!sA%6:S2i!wmMjfi!sg'<g017MS2j!sK$!vf&!uy&!uA&!sQ'5!y|/!|VGnQ20fl!|V]m!|V%kfj!|VIj!|V7i!|V:p!|VW!xz$kQ!zn3!yk'!y#'t!tY$!y#+!s5&!yf/lQ!zU0!zH-k!zH1k!s`6!zC:!s`0v!s`0f!s`&!z>7k!z>&Q!z9%l!yv+k!z9&Q2h!s<2!#7j$!z/Nmfl!sb'<Q!z&-k!z&%!s,$!u$$!sL'!z&2!us'm!vU<l!vU1l!vU3m!vU<!s`0v!s`0f!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!}WQrQ20fp!}W]q!}W%ofn!}WIn!}W7m!}W:t!}W\o!y<<n!y<1n!y<3p!y<<o!y<1o!y<3p!y<9o!y<1p!x~+o!y<-!s<1!y<Tqf!sb+!y<0o!y<%!s,$!u$$!sL'5!|i7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<$u!s,%!u$$!sL'5!|,OvQ20ft!|,]u!|,%sfr!|,Ir!|,7q!|,:x!|,\s!xX<r!xX1r!xX3t!xX9s!xX1t!xB+s!xX-!s<1!xXTuft!sb'!xX0s!xX%!s,$v!s,%!sL%5!{I0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$v!s,%!sL%5!zeMzQ20fx!ze]y!ze%wfv!zeIv!ze7u!ze:|!zeW!wt$w!wt9v!wt1x!w^+w!wt-!s<1!wtTyfx!sb'!wt0w!wt%!s,$v!s,%!sL%5!z%-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$v!s,%!sL%5!yYK~Q20f|!yY]}!yY%{fz!yYIz!yY7y!yY9p+01A!y\W!wO${!w9+z!wO-|!s<+{!wOW}f|!sb'!wO0{!wO%!s,$v!s,%!sL%5!y4+hf}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$v!s,%!sL%5!xqHp+01CQ20!w4$!xw\p+01B!xz$p+01@f~!x}I~!x}7}!x}=E!x}Wh!ta$!wC+~!wCV!uU$!v@%1w!su$!wL2!s:&Q1u!s0+v!s0+!sX+5!xz&!tGQC!tL$!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!xwJG!xw&E!xw`F!xw+D!u6$!xzH!sP%!x}5!us$!y$=I!y$W!wFQE!u@$!vl&C!wF$1Tg018]S2k!sG$O1Q1T!sz&!s6+Q2Ug01:2S2l!t1@!t#&DO1O8!v\$!si%!za%V!s3$g01;BS2m!s\'O2S2nQ1FO!#`]2p+01G!#nS@!yQ1E!yQ+E!yQ+E!yQ+E!yQNK!yQ&I!yQ`J!yQ+H!uB$!yQLG!yQ:F!yQ=M!yQS!sP%f0Q!xe%G!xe2H!xe'Q!x`IG!x`'I!sd%!x`-HQ!xN=J!#s{B!t`,I!t`RH!t`'!|i%!t`/I!t`>K!#pV>!z-1I!z-+I!z-+I!z-+I!z-NO!z-&M!z-`N!z-+L!u@$!z-LK!z-:J!z-=Q!z-[!x?,K!x?RK!x?'!sd$L!x?/L!x?>N!#uoB!tNKL!tN'N!tS$!tN/M!tN>O!#rb<!ye1M!ye+M!ye+M!ye+M!yeNS!ye&Q!ye`R!ye+P!u>$!yeLO!ye:N!ye=U!#4m\!x,KN!x,'!uD&!x,-P!x,>R!#wiA!w-&!sf<S!#wi:!xk1Q!xk+Q!xk+Q!xk+Q!xkNW!xk&U!xk`V!xk+T!u<$!xkLS!xk:R!xk=Y!xk]!wE$S!wE>V!wEIT!wE+T!wE+T!wE+TO1O5g01;_g01<:S2o!t%$O1g01=YS2p!s5&f>O3Q!sC/?4S2q!s8&WO1Q!sP%WO1f?O3!s4-!~i3W!t]+W!t]+W!t]+W!x|%!w%%D!#qe'p+01XO1O2Q1eQ1^!$R0,2S2r!w[,!sX+u!sX-!$R\6!#_8&!sM-y!sM2g01?OS2sg01@cS2t!tp&XO!w<$!s5$!sW&1S2u!t'-g01BBS2vg01B_S2wg01C?S2x!sA%C_S2y!sr/O2O1S2zg01E@S2{!sA/S2|O2Q2vQ2wQ!sf$Q!sa%!tF'O2S2}O1S2~Q!s_%!s?-30!ta&UQ1VQ!so$1UQ2~Q2z!z>/!}0J^!}0&\!}0`]!}0+[p+01Z!}0LZ!}0:Y!}0=`!#K7U!z35Z!#eG$!yy<[!yyI[!yy9Q2sQ!yo+[!yo%!y`/!xi6!sO'!yL$31Q!yG+!s<$S32O2Q!xi1!s9$!xi%31!xi1!uH7\!uHI\!uHF\!uHK\!uH,3!uH,!s<$S34!uH54!uH,3!{1Tb!{1&`!{1`a!{1+_p+01^!{1L^!{1:]!{1=d!{1cu!tG'!xGF_!xGF_!xGK_!xG,5!xG,!%%[$36!xG56!xG,5!zg>!tw$`!twF`!twK`!tw,7!tw,!$3M$38!tw58!tw,7!z>Rf!z>&d!z>`e!z>+cp+01b!z>Lb!z>:a!z>=h!z>cv!tG'!wvCc!wvKc!wv,9!wv,!s<$S3:!wv5:!wv,9!ym2!tN/d!tNKd!tN,;!tN,!s<$S3<!tN5<!tN,;!yDPj!yD&h!yD`i!yD+gp+01f!yDLf!yD:e!yD=l!yDY!wM/f!wMKg!wM,=!wM,!s<$S3>!wM5>!wM,=O!#3b2!t/7h!t/,?!t/,!s<$S3@!t/5@!t/,?!xTNn!xT&l!xT`m!xT+kp+01j!xTLj!xT:i!xT<20!~r]!w-7j!w-'!w',!s9&!w$2!sE+k!sE&!#FS%!sx4!sF&!s&$2!sf6l!sfBl!sf,!x3I22!x3%20!x3_21!x3+o!y0$!x3Ln!x3:m!x3=4!x3W!ve1n!veBo!ve,g01FcS3A!#8g,t!vN$!sg%D!$-|$!vh&!$B_9f0!$BR'!vK$!t&$7i241z!tr$4ftQ2rfEO6!st,1!$CU=r!su0!tX$O7Q!tr0u!t7+!tr03!$9z1!th,!sW$!z7%7!tc&q!#BV+fB!tj/2!$:h2!sN+!st01!tg7v!t6+!tg04!$2\1!tg,!sW$3!tg0n!#=#+f?!tg/3!$3J2!sN+!st0!u]&g01G?!{MC!%;^'ra!{Z/,2HH!{I%!}[&F!sD$!yj$!sN&]Q!%GX$2=O1S3BO2S3CO2S3DO2S3E!sa-Vp,1SO2S3F!zO$vp,1S!%D><!s+$2IO1S3GO1S3H!zj$!s$-S3IO2S3JQ!t=%KO2S3L!t='X!{n$!yp&O2S3M!tB%!z+,2rO2S3N!sd$O2S3O!tx/!xg+O2S3P!sa'c!sa0Q!tG&RO2S3S!sd1e!sd,T!sd'!wx+!#Xs$!#BI'!tL$U!ss&VO2S3W!ss1X!ss,X!ss'!$VL,2S3Y!sd&ZO2S3[!sd19!sd,\!sd'9!}$-!w@'2K!vu']O1S3^O2S3_!s~&`O2S3a!s~/g01HXS3b!yY$O!#3j&vQ!s8+Q30O2!v{+c!s_/IdS3d!s_-X!s_$!s8'!|O&2uO2S3e!sj-fO2S3!ue$hO2S3iO2S3jO2S3kO2S3lO2S3m!#9C$3EQ3m!#8fI:!#8f%8!#8f_9!#8f&27p+026!#8fJ26!#8f825!#8f<<!#8fU!v0&TQ3LQ3l!v9J>!v9&<!v9`=!v9+;!w6$!v9L:!v9:9!v9=@!v9W!v0%TQ3OQ3k!v9JB!v9&@!v9`A!v9+?!w6$!v9L>!v9:=!v9=D!v9W!v0%TQ3SQ3j!v9JF!v9&D!v9`E!v9+C!w6$!v9LB!v9:A!v9=H!v9W!v0%TQ3WQ3i!v9JJ!v9&H!v9`I!v9+!s5$F!v9LF!v9:E!v9=L!v9W!v0%TQ3[Q3h!v9JN!v9&L!v9`M!v9+K!w6$!v9LJ!v9:I!v9=P!v9W!v0%TQ3aQ3g!v9JR!v9&P!v9`Q!v9+O!w6$!v9LN!v9:M!v9=T!v9W!v0%TQ3cQ3f!v9JV!v9&T!v9`U!v9+S!w6$!v9LR!v9:Q!v9=X!v9WcQ3fg01JoS3ng01LES3o!#J$%Up,1SQ3Ig01MVS3pfnp+01bg01NmS3q!#OW12T!#OW$S3rO1S3s!#DR&wQ3r!s>%tQ3qQ2}O1S3u!sD'~O2S3vg01ORS3wQ1^Q!#I\$x!#H5%1^O2S3y!sU&3B!#CZ$1VQ3CO!#{y%S3z!s/'{!sN&!s\%|g01P:S3}g01PVS3~!t,%f1O3pB0000i252Ha!v+$5S40Q3|Q3}!t9'!t-+!vh$5S41Q!to%1aO2S42Q!td+1a!td+1b!td+4!wO&S44!t#&!tO%1a!tO,!tI'5!tI0!sk,!tI'6p,3HM!zf%!#Fg%Q:S47g01RQQ2mg01Si!#Nd&1L!%^E$48O!#ld-2O1S49O2S4:Q1XQ49!%^q&!%o+$4;O2S4<O2S4=Q1TQ4:Q4<Q3Ff0!s1%f6g01USS4>g01Umg01VS!w1'O2Q3yeS4?O1S4@Q43f9Q!s3%AQ3zp-0!y>$Lg01W4S4BO1g01W`S4CQ!s3&X@S4DQ1Df1O2S4Eg01X^S4FQ1D!sE$Y<S4Gg01Y`S4H!s;'ZKS4Ig01ZjS4JQ4Jg01[JS4Kg01[jS4LQ!sQ&Q4IQ!sG$Q!sB$\NS4M!sB:]2S4N!#}C$]]S4OQ1DQ1VO2S4Pg01^@S4Qg01^gS4R!sA$3O2S4SO4g01_JS4TO7S4Ug01_jS4V!t27f3O6S4WO7Q2ZQ4JO1Q4UO8g01`N!sU,KO2S4Xg01a0f0f2Q4>Q2Fg01abS4YO2S4ZQ1I!s9%bBf0f2O2Q4YO3dg01bn!u&%f1O3O4S4[i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zW$9i2:4__p!s4%:S4\!x9&!zE'f0O2S4]f!#Na%!tE$2S4^!z{-9!s+$:S4_f0Q3!%P`$WO3i2;7__arith!tG$;i2<7__sat24!s7$<i2=!s7&2!s7$=i2>2H!|@%>i2?1H!s1$?f1f0O2n20010!s#$12!s/&i2@1a!sb$@i2A!ss&1!s7$A!sy'B!s=&3!s7$B!tI'C5cstr0!s5$Ci2D4cstr!s4$DQ3sQ3tQ3uQ3vQ3xQ3{Q40Q!~{,LQ1;O1S4`O2S4a!#3'+4`!#3'+]Q1^!s7$S4!#36,c!s/'d!#36/4`!#364e!#36/4!#363fQ42Q44Q45Q!#3B'!~5/1UQ3J!s^$!~='Q!}n$Q4AQ4cf<!}t&g!}t/!}b$Q!}j&Q4EQ!}V&Q4G!{Q7Q!}89Q4WQ!}69Q!}1'cMS4hQ1DQ4SQ!}:%3IO2O3S4iQ!}7$d0S4j!sG$!}X%^O2S4kQ10Q!#Kk$S4lO4Q4TO7O7S4m!|z,!tF>Q!t'$Q!s~&kQ1<O3S4n!sn'8Q4XQ4[!|T%!|H%!|?%!|7%!|/%!|++f1!#WX$f0!u1$S4o!#Vg&4p!s@&1!s@$!x%3!|<&f0Q3F!|9$ZO3!|-'E!zi&!tM%E!zi%!{-%!{{%!{vC!{q%!{f/!{[1F!t/&5!s7$F!t5-C!{a%O:!$Ru$dSS4q!yZ%g01dmS4rQ3!$vD$!s>$g01f8S4s!s;$!#_~$!sT$I!#6K%tO2!sQ'!si%gCS4u!si0Q2vQ!s9&!#\70JO1S4vO1S4w!#:U$xO2S4y!t4&!t%%O2Q3nQ!#@U'V!#]h-Q3pfop+01_Q!#@P4U!#@P%4zO1Q!#@M'4z!tf$!~P5!|rA3X!|j53zQ4\Q!#5b$Z!te+fH!xT'!xCs!x+/g01hQ!#Ey%3HWFO2S4{!#7q&!%y?&!%b<'2S4|Q1X!s8,!#eb+19O1S4}O2S4~!{;$50!vj6V!vj&51!vj/51!vj;aQ4dQ4eQ4f!#6H%!t0$5!#BE,4}!#6@'4~!#65'5!#BE&5!#BE04}!#6535!#BE0!sk,!#65%56!#65EY!#65953Q4gQ4cf?Q4?O1!#68+!#6;4g01ifS57Q1DQ!#A,$!vd$8f1g01jDS59Q1DO1O4S5:!#6dZ!#?e84O6S5;!#5_A!#6z%g01jbS5<!s4$!#@~$!&45%2S5=!#6z&cO2S5>O3S5?O3S5@Q4QQ!#6},!#6zH!s]&!#6lJi2G4__x!#L5$G!#6z0DQ1Tf2!#6}'1ef!&4r%5A!#fm'!#7%'1ef2!sD&B!#73:G!#79+!{t/!}r+OO!#@?$;i2H!#6?%8!s7$H!s+$!#7N/i2I2H!#B+$I!~=%!~7`!#7I%i2J!tG&!vD%J!tM-!~Z&!s+$?O:!{1$q!{-'!#7\0Q!#7W%!#m&,!|7$g!#7\$5C!#7\-YQ!#7W24y!s_/!sT%O2g01kES5D!tG-J!#7w&1!&2E0!&,{41!&=<$5E!#qT2!s$,S5F!tP+!#rL;!#rU0!suAG!#9@/!u&-o!#:9-1oQ4xO2S5H!#9o1S5If!#{7$lXS5JQ5IO1Q!uu0YQ!u%-5G!vS5!sO,!tB-5H!v|7S5Kf!s6$JQ5KO1g01mm!#w2dUQ1V!sN'O2S5LQ1U!s6'Q48O2S5MO2p+02H!%IxNp+02[p+02Z!#|b%YO!$O6%!s0%v!s0+w!s0&!%~h$!#z7'[!%B;D!t,$!vA$!#}s-!s8$!%7r,!ss&!%8W8!si4u!si>!%0;8!si4v!si3f!si,!%%?5!sT'!#[i$g!sR'!sI$!sE-!${8%!sB83!sB$!$olO2\!t`%!sk,!$t412Z!ww+Z!ww+Z!ww+ZO!%I~Tp+02`!#_N%^!#_N__!#_N']!uB$!#_NK\!#_N9[!#_N<b!#_NU!yL+]!{+I\!{+4\!zA6^!{+?]!{+4]!si9!{+=]!{+4]!{+6^!{+<]!{+4^!zh/]!{+1!sB4!{+W_!t`%!sk,!{+3]!{++]!{++]!{++]O!%K$:!t'$!w6?^!w64^!w66_!w6?^!w64^!w66_!w6<^!w64_!vr/^!w61!sB4!w6W`!t`%!sk,!w63^!w6+^!w6+^!w6+^O!%KaRp+02d!#3:%b!#3:_c!#3:'a!u@$!#3:K`!#3:9_!#3:<f!#3:^a!z5?`!z54`!z56b!z5?a!z54a!z56b!z5<a!z54b!yq/a!z51!sB4!z5Wc!t`%!sk,!z53a!z5+a!z5+a!z5+aO!%LZ8!t%$!vI?b!vI4b!vI6c!vI<b!vI4c!v,/b!vI1!sB4!vIWd!t`%!sk,!vI3b!vI+b!vI+b!vI+bO!%M2Pp+02h!}V&f!}V`g!}V+e!u>$!}VLd!}V:c!}V=j!}V_e!yH?d!yH4d!yH6f!yH<e!yH4f!y+/e!yH1!sB4!yHWg!t`%!sk,!yH3e!yH+e!yH+e!yH+eO!%Mz6!t#$!u\<f!u\4g!u@/f!u\1!sB4!u\W!sp%!sk-!u\3f!u\+f!u\+f!u\+fO!%NINp+02l!{|&j!{|`k!{|+!vE$h!{|Lh!{|:g!{|=n!{|W!x['i!x[<h!x[4j!x?/i!x[1!sB4!x[Wk!w?%!sk,!x[3i!x[+i!x[+i!x[+iO!%O04!s}%!tj-j!u-1!sB4!u-Wl!sp$!sk-!u-3j!u-+j!u-+j!u-+jO!%OQLp+030!za&n!za`o!za+m!u:$!zaLl!za:k!za<32!zaW!x,'m!wi/l!x,1n!sB/m!x,Zo!vk%!sk,!x,3m!x,+m!x,+m!x,+mO!%P//!sx%!te-n!teY3!xR$o!sk-!te3n!te+n!te+n!te+nO!%PJM34!yj%32!yj_33!yj'31!u8$!yjK30!yj:o!yj=6!yjWh!tj%!wd,!tH,!wdR3!vL%!sk%1!wd531!wd'!s0%v!s0+!sX+!%PVW34!tL$!sm&2!tG62!tG+2!tG+2!tG+2!%6OL38!y'&6!y'`7!y'+!s'$4!y'L4!y'933!y'=:!y'W!wFQ6!u@$!vl&4!%PV%!%Jj$36O!%Jj/!s6&!%=@K35!%=@%37!sd%!zW%V!wJ&!%89:38!%P:M!tb%u!s0+v!s0+w!s0&!y5L<!y5&:!y5`;!y5+9!uB$!y5L8!y5:7!y5=>!y5S!sP%f!%P:%38!xN29!xNR8!xN':!sd%!xN-9!xN>;!%P:K3:!t`R9!t`';!sd%!t`-:!t`><!%P:K!t`%u!s0+v!s0+w!s0&!z-L@!z-&>!z-`?!z-+=!u@$!z-L<!z-:;!z-=B!z-[!x?,<!x?R<!x?'>!uY$!x?/=!x?>?!%P:i3=!tN'?!tS$!tN/>!tN>@!%P:I3>!ye+>!ye+>!ye+>!yeND!ye&B!ye`C!ye+!u>%!yeL@!ye:?!ye=F!#4m\!x,K?!x,'!uD&!x,-A!x,>C!%P:D3B!sf>D!%KsG3B!xk+B!xk+B!xk+B!xkNH!xk&F!xk`G!xk+E!u<$!xkLD!xk:C!xk=J!xk]!wE$D!wE>G!wEI!%h5'3!%h5'3!%h5'3EO!%P:$oCS5N!veC!$$p=Q2dg020XS5Og021CS5PQ2d!&I2&!s%/dO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO!$9@$!$:n$8O1S5WO2S5Xg021[S5Yg022@S5ZQ1DQ5PQ2wQ1Xg022_S5[Q2dQ1^Q4>Q1!$ES%5\Q5VQ5W!s:&!sr%]O<!$;]43FO1O1O2S5^O!$;]-!#s?$!$?IR5!$?I8!$Hz2!$9F%!$9A+!$8M?kg023AS5_!$81%!uD%`!$7B%!$7@:!tZ$!s1$!$@S~DO4O>Q2V!yS%g023hS5!#f&$Dg024ES5bg024aS5c!s<%O2S5d!yM%5AQ1F!z/%2sp!z41O6S5eg026SS5f!s`%Q1VQ1VO4S5gO4S5hO3g0273S5i!sF&5hO3!|A%1!$|v$!#~V%g027PS5jQ1<f0O2S5k!z+%5kQ3NO2O2S5lf4f1f2!v0%S5mO2i2K2Hx!vG$K!s+$!t#$5l!}B0!%m/1!sQ$!}B$!|ca5QQ5OQ5P!s/$!|%'!$[b$!'HA$5n!xt&oQ5YQ!{|1Q5[!s^$n!{c'nO2!{t&!{i:H!{i'p!{i0p!{iYo!{ivO!u?'S5qQ5_Q!{dFo!{d~!{d9Q!{_'Q5bQ5d!wK$eQ!zk%rO3Q!zf,r!zf2!#z&&!zW/Q!zW%sf6f1Q5m!#8y%!zI/s!zI0L!zIzR!zI'R!zI,c!z<&t!z<:RQ1c!#75&c!z<CJ!z<'u!z<0u!z<Yt!z<u5>!z1Jt!z1~!z1JR!z1,v!z10v!z12e!z16U!z1%wf8!z1;w!z10N!z1zT!z1'T!#5T/jO1S5x!z9&y!z9:TQ5x!#5O&x!z9CL!z9'!$V]/5!$V]X5y!#5O{xO2S5{!zDJy!zD~!zDJT!zD,|!zD0|!zD29!zD6_!zD%}f:!zD;}!zD0P!zD:g028:Q1F!zC/!#?M3p,2HLO8!st$Dg029PS5~p,1S!y}%60Q1VO3g02:0!sqLX!%@K'g02;F!s^P!%<p,g02<_!u6PQ5~!vq-!u6$1!u6'>8!tVR!%?-+62g02?O!sfQ!%>',g02@d!u?U!$+/+O2S63!u?'B;!sqUc!sq04!sq'CR!sqK4q!uM'!%?q-!t-$3e!su$!u]$Dg!tjLUQ1!$Co+!sc$F=!scRc!sc-GS!scK3Mp+03V!']~;p+03]!%w_+=!#R0%^!'Y1%5W!'[8$65O2Q1R!{N$!#R}/!sU11^!sU&6!sU$Q!&;W&3!wP$7O1S68!sd>LQ11Q2!sM$9O1S6:!st&;!st&!%J45!$VZ,!%I|56<O2O1S6=!tCA2!%Jj$6>O1S6?!tC&@!tC&F!#31$HhS6A!$T5'1cO2!$f4+Vn!#6Z&20000S6BO1S6C!tC@3GO1S6D!t;&E!t;$g02IE!s}$:O1S6Fg02JSQ!%xl06!s^$H!t&@4vO1S6I!t&&J!u?%4!vq$K!wEDJ!vX%L!sd&M!u}-Q!ux/VO2Q1V!u{'!ux3NO1S6O!t;AlO1S6P!t6&Q!t6%1!'pl1!s%4!'cv6S6R!s,%SO1S6TO3!uV>!%\M$S6U!tF&V!tF,2Q!sn'WO1S6XO3!#Zd0!#]VIa!#]V%_!#]V_`!#]V'^!}Z%!#]VJ]!#]V9\!#]V<!'1WV!w$/`Q!~~BaQ!~p$!~[7aQ!~=$!}Y7aQ!};$!|W7aQ!|A$!{n7aQ!{X$!{P7aQ!{5$!zV7aQ!z@$!yS4aQ!y8$!x{7!sg1b!uY=b!uY=b!uY=b!uY=b!uY=b!uY=b!uY:b!uY9!{TJe!{T&c!{T`d!{T+b!w<$!{TLa!{T:`!{T=g!{Tbd!xX=e!xX=e!xX=e!xX=e!xX=e!xX=e!xX:e!xX;!se1f!u<=f!u<=f!u<=f!u<=f!u<=f!u<:f!u<7!zlJi!zl&g!zl`h!zl+f!vu$!zlLe!zl:d!zl=k!zlbh!x;=i!x;=i!x;=i!x;=i!x;=i!x;:i!x;9!sc1j!tw=j!tw=j!tw=j!tw=j!tw:j!tw5!z2Jm!z2&k!z2`l!z2+j!vV$!z2Li!z2:h!z2=o!z2bl!wv=m!wv=m!wv=m!wv=m!wv:m!wv7!sa1n!tZ=n!tZ=n!tZ=n!tZ:n!tZ3!yPI41!yP&o!yP_40!yP+n!v7$!yPLm!yP:l!yP<43!yPa40!wY<41!wY<41!wY<41!wY941!wY5!s_12!t==2!t==2!t=:2!t=1!xnJ5!xn%43!xn`4!xn'42!up$!xnK41!xn940!xn=7!xnb4!w<=5!w<=5!w<:5!w<3!s]16!sx=6!sx:6!sx/!x4J9!x4&7!x4`8!x4+6!uQ$!x4L5!x4:4!x4=;!x4b8!vw=9!vw:9!vw1!s[1:!s[::!s[,!wRJ=!wR&;!wR`<!wR+:!u2$!wRL9!wR:8!wR=?!wRb<!vZ:=!vZ,g02L!#a8$UQ1VQ6NO2S6YQ1XQ6N!#ds%ZO2S6[g02MW!sO-BO2S6\!sO$B!sO&]O2S6^g02O8p+04>!vj++04=p+03_O5g02PPS6_!$[K$4>!#`g&4}O2S6`Q5!#h^,5g02QX!v#$!sq/>p+03`O5Q!sl+?!#aU3!#b#$a!#Zp$bO2S6cQ5VQ1d!sg$!t&&Rlp+04@!t&/?p+03a!t&/@!t&+VO2S6d!tp$!#l$&5!&1R%6d!s+$!sZ'Bf0!sM1!wf$4f0p,1Sg02T=S6e!#X~%6!s],A!t6$!s_0g02T^!$6s_!%-^%5S!#vh%!s7,O!#vm'3O1!%8k$6f!#vj8!s['!sS+!#~/$L!%E&&6gQ5SQ48!s?&!sr%h!#w/64A!#cR&iO1S6j!#w2+6i!s>%k!#w5$g02V3S6l!#lA2mQ3PQ3|!zE'4O!%C}+000S6nQ6l!#p%2oQ!&-a$1V!s7&p!se'1!se3qQ6lp!#rs+rQ3FQ!sU,0!sU3s!#y+:!tT$!#o>0tQ3T!u0-3!sr3u!#y`56f!%fB'7!%Zw$6vQ43f:!s3&w!#yni!x9-xQ!$95'!x6%y!#y~B6f!#y~&i2L!%FM$3!%a/$Li2M!s7&!sH%Mi2N2H!#4^$N!s+$I!#zBGHi2O!%GO%9!s7$O!su'P!t-&!%aS$P!tE'Q!s=&!%TK$Qi2R!s7&!%Ih$Ri2S!s7&!%Y%$S!s+$!#{9'!$#}&SQ2_Q5VO1S6z!|>%48Q1SO2S6{!$#}9!{n$6hQ6zQ1S!|8'!&n,$6jQ!{E'Q6mQ6nQ6oQ6qQ6rQ!y`?tQ!y29{!$#l'!y'$Q!x|f6y!xl,!u'$!xiC{!$#i/L!w\%!xMU!s+$!xB&!s+$P!sv-Q!s+$R!s+$!wn2O@g02Vd!$#t%!#4U%g02X1!$>n?6|Q5gO4!$$S&SQ!s7&O2Q4{Q50g02YJS6}g02YkS6~g02[9S70!#7O%Dg02\ES71p+04Fg02]OS7!&Bn$HQ1Dp,1S!s0%Q67!s9'!#pI%!s=&G!s/&49!s8'N!s/'B!s/&!%^7'!s5%!#:Y$C!s6+!#59'!t-%+04B!s1,AQ2L!xQ$!+QT-!s$/g02]lS7!s0%_9S74!$J&$!t/$1v!s0&g02`KS75!s5,b1S76!s5&O4g02cWS77O4S78O3S79g02daS7:g02eoS7;!$IU6!s%U6zO1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SQ4}Q5VQ!u?;!sL%TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O4S7\Q2HQ6~Q7:Q7SQ6b!t$,!sK%]O1S7^O4S7_!sP%g02g=S7`Q2Ng02hKS7ag02i=S7bQ4`g02jKS7cQ7cQ7^Q7[O2S7dg02kYS7eg02lgS7f!+gc$7gO1O2O2S7hQ!t[%i!t['!t+&mES7jg02n7S7kg02oES7lQ7eQ1VO1!t'&mQ7lQ7h!s<$!#9#%1S7n!t#%o!sS'O4S7p!t+/Q7jQ7[!sE/q!uV'30Sg031aS7rQ7!%z2$LQ4wO1S7sO3S7tQ7rQ7dQ7gQ1VO3S7uO2S7v!t+1aQ!v-$!u~$dQ7eQ7f!$G#,7w!uq'x!uq&y!tk4kQ!uR&xQ!uE'z!t~/{!sX'q!tHF!+l_'7|!tH'}!tH&~!tH=}!tH'80!tH-81!tHO!tE%8!sl$3O2S84!tF%85!tF<84!tF$S86O2S87!tI/8!tI4:!wj&!zv,]O1S89O1S8:O4S8;Q2LQ6~O1O3S8<O3S8=O3S8>O3S8?O3S8@O3S8AO3S8BO3S8CO3S8DO3S8EO3S8FO3S8GO3S8HO3S8IO3S8Jg032mS8K!#6z&Q!#JD0!%`\+5g034=S8L!#6</1DQ1I!s8/f0O3!#H^$!#Et5C!#Et%8MO1S8N!#Et+8M!s>%O!#=UG52Q54Q55Q!%he0!#=a;!tp1!#Lp+3!#=x453f=!#D'$8PQ3zQ!%x-A!#D%?Sg034[S8QQ4S!#>$A!vP$9S8R!vo+f0!vh%1!s>$Sf0!u,,!#Bj$;!#=M,!#>W~!#>W%i2T!#CX%!u/%Ti2U!s7&!u:%U!s+$!#>y%Q5~!y:-!%p,$eQ5WQ2w!#Cv$8TO2S8UO2S8VO2g035BS8!+=q,8VQ5OQ1TQ3XQ1!+<d,8VO2S8X!#Wo$!sB2!t6/5WO2S8YO2S8ZO2S8[O2S8\g035eS8]Q3XQ8X!s+$[g036NS8^Q3!s7$4>p-0Q3XO2O3Q5Y!wV$DQ1X!wY$!vy$3!s4%Q1Dg0374S8_Q1X!w5%O1i2V1y!sM$V!sS%S8`!z85!#F6%!$=q+Q8VQ8Zg037RS8!$CJ&!s%0]!tO0!s19]!sS&!t+$g0388S8b!ty+8[S8cQ1]!ty&4O2i2W1m!sc$Wi2X1n!s1$!$a2$^Q5\Q8UQ8YQ!t^9e!t^Fe!t^/Q!tY'Q8cQ1e!tT,!tO%!tJ&!x%$Q5]Q8TQ5Wg039?S8d!#J#%!s%%2wQ2w!tA:5Z!vy'wf0O!#ZY&3S8e!$KF,OBOBS8fO<O6Q8NQ!#3{f!%w?%!z/%g!%w?+8Y!#U]%VQ8Z!#QH&S8h!s/'i!%w?/8Y!%w?38j!%w?/!sk,!~x$5S8k!#5F58\!$Lo-8hQ6wQ43Q8PQ53f@!#55%l!%w-$!s%+!xS7DQ2HQ4Bg039dS8mg03:PS8n!yf%;9S8oQ1DQ5!~&$pQ!s?$Q!s:%2dO2S8q!s:1!+2c%2S8r!s9'`O2S8sO3S8t!#G_$3;bS8uO2!#6u&O3S8v!#N++7!t?$!s+%8f7!s1'!#NC$!s6+!%y1$6O2S8wf7Q!%y++8xO4S8yO4f!sr2!sg&3!sg05O2S8z!sg1{O4!tE,!sR-4O2S8|!sR1}!t_27O2S8~!sJ090O4O4S9!s2$2!%zqZ!#9}?PQ4Q!%zE%3G!#Q&'S93!%{Q:9O6S94O7S95!%zC+!t_QU!%|7HQ!%|2/4O2Q5>O3S96O3!%{t/S9!%{w/!v;y6>O2S98!tA+9!v>;:O6S9:!t_~!t_'9!wt-;!t\;;O6S9<O7S9=!t_~!t_$5E!t_->!t_;<O6S9?!v=y5>!t\,17O2S9@!#B8'!s^?9@Q4QQ96!&&\'S9A!tn,!{'ZSQ5_!&&y,7S9BO8!s$,!&:vEGi2Y4__x!#GX$Yi2Z4__x4!s4$Zi2[4__x!#iT$[i2\4__x6!s4$\i2]4__x!&sx$]!s+$:i2^4__p!#;9$^i2_4__p!t$%_i2`4__p!t$%`!#8ED!#nG&f6O2S9Cf!w1$!%}B$^Q!&+R,3!&+R$9E!&+p%S9F!#sj%!sd$!s]$Gf:O2S9HQ1TQ9Gf<O2S9I!s3&!}%$J!sW'c!t=%KQ1Uf6Q1ef7!t,&LO2O2S9M!s\$CQ1Xf6Q4bO2!#fb0!s+>!&-10Y!s+$Z!s+$[!s+$\!s+$]!s+$:!s+$^!s+$_!s+$`f0Q3KQ3RQ3VQ3`!#[c,!#hQ&!#jd&!#o1$!&8#+dp+04[!#D$,p+02=p+02Ap+02Ep+02Ip+02Qp+04RO!$`{$!#IQ$T!#HM,!#H_$O!x,$!#a0~!tB%Ui2a!#IR%!&1#$ai2b!s7&!#gF$b!s+$!#a^+3O6O8Q1zQ4C!+s@$9NQ9N!#w5&?Q9NO1S9Og03<NS9P!#P{%E!$V9$g03=TS9QQ!#a$$GQ!#`{~!#`{+D!#`{=CQ!#a--!#`{@Q7!s'$!#`q&D!#`q'DO1Q!#`l$!s0$6!s0&O4Q77O4S9RQ7SO2S9!#wE$O1Q5VO4g03>^S9TQ9Nf0O2S9U!#yT%Dg03?@S9Vf0O1Q9QQ9RQ7[O2O3O2i2c2bs!y-$cO2eQ!#dy+Q78Q7\O4eQ6}Q6~Q79Q7_Q8IQ!#UH-!#wc,C!zt+CO1f4Q!#UE$!sB-!#UF&!vb+!#UG,!#Gsi!#Tp;!tB%Q!tq+Q!#Tr:Q!#Tk$8RQ8Sf0!sT&X!#SA~!#SA>!s+$!|h&!s+$!#S',!vx,8VO2Q8W!s80!#Rb%!#Ir$!s?+O2S9WQ1X!sc2S9!#Ru%!sC4ZO2S9YO2Q8]Q9WQ9X!s+$YQ8^!s/$W!#RS%9W!#RSA8`!y<7!#q;&!tm,!#R+$Q!#Myq8gQ8iQ8jQ!#Lb7!vE2S!tV$!u}+S!u}&!&E50!#M00Q!#M%3!#M+@Q8m!#LM/5!wJ$Z!s:'pQ8tO3S9[O3Q!#L?0!#L<8!#KN/2Q8}!#K/93O2S9\!#Jc-f7Q8xO4!#LC;7Q8{O4S9]!#MF5!#KF$O4!#K@C!#DRA5_Q!#Ga'!#D#B!#Ju[9:!#JuF98!#Ju%9@!#Jm%^!#Jm1!tqF!#Gr~!#IS$a!#Gr,_Q!#GWz!tA/1N!tA-`!#I5:=O6S9a!#I5~!#d<'S9b!#H1C4QQ9^!sV+c!tf-!#H<0!#H>H!s+$Y!s+$Z!s+$[!s+$\!s+$!#Gn%!s+$^!s+$_!s+$`i2d4__p!#HX$d!#3$G1XQ!,]e$!#Fg%8O2S9dQ1Tf:!#Gf%7Q!#G\'O2Q9IQ!#G-$9Gf@O2Q!#Fj%GQ1Xf7!#FjP!#Fpg!s+$d!#Fv/X!#Fy0X!#G&R!%x8$!#F{=!#;]$!#F{~!#F{G!s+$!&iT$!#Fe;!#F]-9OQ!#FP2Q9SQ6b!#CZ'Q!#CK+Q!#CF0^!#CF$!uK$!#C@6_!#C@0iQ8H!#Bq%2vQ2v!#<s,!#gr+S9eQ7gO2S9!%BM$U!#qR-!t9%4S9g!#C4~!tA,!tv0Q!tv2h!tv&i!#=,,!#CL3!&[2;Q!&Za\!#4RD5=!#3z'jQ5;O7S9k!&idISQ4Q!#]x&!s+$5=Q4SO3S9l!$1q%!ul%mO3!#:-&!#4jL!&Z+/!#S;%1O2f2O2S9nQ1Uf!w9&f2f!w&$o!t<$O!&Yt>1U!#GH+!'E0$9p!s8-!#Qq,4OO4S9q!tj$!#Gk~!#GkQ9fQ4bO2S9rQ8W!s4%!{DN!&dN-!{PT!#EL&!{M/S!{M2s!x_&t!#Eh$9t!#7v%!{Z;4c!#EaV9[Q8uO2S9u!#Eu2!#Ej+qQ8sO3!#Eg%S9v!#Ej+O3S9w!#Eo8!#Ei+!#jV$!#hz$x!#D`e!|s-y!#Dc~!#DcE5=Q!#hD3O7S9z!tD[9Q!#ek${!sg[;Q9?O7S9|!sg[>Q9aO7S9}!sg[!#B{H!#e&&S9~O7S:0!#e,C!#F,E!#6;,4SQ5=O3S:1Q9mO3S:!#FA':3!srA:2!#ev1!#D]~!#D]-!s+$!#DUN1O2S:4Q!#DN03Q1ef4Q1cO2!'Rl+:!$Uc+f8O2S:6f<O2S:7Q1TQ:6f>O2S:8!s3&@O2S:9Q1TQ!#e%,8!#e%$::!sv%;!#4q1f7!s~%<!#4b$:=O2S:>Q1XQ:=!#E]~!#E][!#ETA!$+K+!#E]LS:?!xy$!#E`:!#;-~!#;-4!#E`63S:@O6!#BF/9rO2eQ1UQ9QQ78!$>P$:A!s4'hO2!#E45i!#E40pQ8G!#E4%!#Di$!%Hk%Dg03@=S:B!%;x&3@[S:CQ!%E30:!$Q]'!%;|4:E!%9\%:Cf0!$R++!sW<O2!%Bi$!&r/$4S:FQ8LQ2FQ4YQ2F!tf+Q!ta'!s{,!tJ6G!tJ+!#=</D!#=<0:H!{X&I!$St,:J!tqEi2e1b!tv$e!ts&2N!ts3!sk':G!uP1eS:K!#HV}!tQ+!u;,O3S:LO1!#dc=!$QWAg03A8S:M!#8&T6xQ8QQ4P!#76&6!$Qm;:Lg03A\S:N!#3N$!$Q{/!#EH~!#EHH!xH7!%Aj%O3O1eS:OQ:C!|R$!y`,PQ2qQ1IQ2FQ:PQ2NO3Q1!'+L+:I!#6V&!s</9fO2!sZ'J!sZ$!sJ%g03B9S:Q!t10!#O6~!ta-!#NjB!#;:A!#Eq$9u!$1U,:R!#ENA!s616!s6&8zf6!#d2+O4S:S!#d0;!sZ+|!sZ/S:TO4!sB+!s+%9\!sH1U!sb,w!s@1V!#dg$S:W!#G0B!#F[D!#B`:!$0q;8O6S:XO7S:Y!#Ew]4O7S:Z!#Ew]:O7S:[!#Ew]<O7S:\!#Ew\9?O7S:]!#THH6xQ4QQ!#Do'!#D;o!#D5]:4Q!$&9$9Cf9O2S:^!s3&;O2S:_!s3&=O2S:`!#UK+5O2f?O2S:a!}U/!#CJ$6f7O2S:b!#:p%c!$%]q!#C->9p!$%`N!#B|1XO1fup+02:p+02Bp+02Fp+02N!#Vy$AS:d!w]$!#8W~!#8WMO4O6!#8[7!#?V%P!#?{=e!#8}+Q:D!#8j,DQ4YO3S:fQ6!#8`&62Q:f!#8H+Y!#BW0!#8F}6!#89=Q1!'K@W!#UkD!#m4+:g!~6+:g!}ZCQ!#Md'0O2S:hQ:4!{=/!$R^,fuO2S:i!sc$!y`~!y`QS:j!yc2:EQ!y<09rQ:@!sJ5!#FZ'9r!#H#Ne!sn,!#JA%oO2!s1'!$\S%2S:k!sR%!#JV1p!#JV0qQ8F!#FD~!#FD&!#34+!u9$!zZs!z,/!#F]U4S!#F]1!zpG:h!uR%f!uK%Q!#Fp&!zy/Q!zj~!zjV!z?-AQ!y7:qO4eS:l!y:-vQ8E!#Pj&e!vM$!'=G%p,1SQ7sO2S:mQ:IO2S:nQ1Uf0Q6dO!%/j&!$3N%!#U2$!sb$!sK$Q:Hf0!sK/!zBj!#eKI9v!#e@<!$+@$QO2Q8r!#eH'!#eE-!$+3>!$'&18~!$+9$!$'v'2Q9]!#Fj-!sP&3!s624!$+E%O!$'dBg03C9S:o!{[Vi!$#E,1!#L['p!{k&!#ePF:p!$O+0_!$O+&:q!#ef%!#8_&!$%X~!$%X$4v!$%X+:rQ94!tA\93Q!$OIF!#gE[4U!$+a^9j!#uZA=Q4QQ:q!w?5!y;X!'ai07sO2O3S:s!#u~5:pO3S:tQ!#us,!#fcAt!y92!#fa~!#fa,!#3%C!'N9%of2O!'R4&2Q9EO2S:u!#4c$Q9dQ9HQ!$L:$!#fQ$4O2f>O2Q:;!#5v'f6!vO$Q:=!sn%:<f6!$L#~!$L#Y!#eI<P!#Ib$f>p+022!#IT'>!#IT&4G!$K|&i2f!$JC$4!$BE$fi2g!s7&!%3v$gi2h!s7&!%2W$hi2i!s7&!%2W$ii2j!s7&!%2W$ji2k!s7&!xq%ki2l!s7&!x|%li2m!s7&!$Ks$mi2n!s7&!$Ks$ni2o!s7%5!#<:$o!#;V/6dQ!%>,,2vQ9e!#[U$6eQ9!',9$!'QT'!#B?%SO2S:v!xG%!s<,dO2S:w!#}F%!sW&:w!sr%2vQ:v!s1$!#fH7v!#Bp0yQ8D!$+V+9eQ7wO2S:xQ!$'}~!$'}29h!tE&y!$'ez!$&qV!$&c+!tj$z!$&ca!$&R,9o!sz$!$&I<Q!$%p~!$%pX:x!$%p$:{Q8W!s4%!$%p~!$%p99s!wT&|!$%X$:|!$%Xn!$$f,!$$DD!$#of!#~sD!#>5D!#~5D!#}nD!#|zm:1Q:zO3S:}!#AU'~!#=/A}!#|l~!#|lh!#|b$:5Q:7Q:8Q:9Q!#{V1:<!zW%;0O2S;1Q1XQ;0!#{M~!#{M?Q!#z6~!#z6i;2!#z61:{!#z6%!#z'+x!#:a7y!#:a0{Q8C!#:a%:xQ!#xO=!#x-1:H!wy&3!#q4,;4!#X`D!vU$!#wi,:KQ!#q~$:x!sp/5!#`:+;5!#q~3;3!#q~6:x!#q~';4!#q~,Q:Q!t+0!#qy~!#qy+!#<~C!|GB!#qf,!#obf!#o$D!#naD!#nBD!#m{D!#m\Q}!#m\~!#m\[:^Q:_Q:`Q!#m,3:b!{~&6!#l|~!#l|-Q!#kt~!#kts;5!#kt<;7!#kt0!#f&6!sJ1{Q;2!#f&=:{!#f&`zO2!#_a:{!#er3BQ!#_p/~Q8A!#J:0|O2S;8!#J:~!#J:7!tE$9!#J:~!#J:\!tj$:!#J:p|!#J:~!#J:u;8!#J:$;;Q8W!s4%!#J:~!#J:=!wT$<!#J:$;<!#J:~!#J:~!#J:~!#J:~!#J:E;:O3S;!$NL';>!sdA;=!#J:~!#J:~!#J:1!zW$?O2S;@!zZ$?!#J:~!#J:~!#J:~!#J:+A!#J:1;;!#J:3}!#J:7~!#:s/81Q8@!#:a%;8!#J:Q!wy$B!#IH-C!#J:];8!sp/!$'N,;D!#J:4B!#J:6;8!#J:+C!#J:1!t+/!#J:~!#J:+!#<~C!#J:~!#J:~!#J:~!#J:2!#5_'!#J:~!#J:r!{~$E!#J:~!#J:~!#J:~DQ;!$QQ=;F!#J:E!sJ/;;Q;A!#J:=;;!#J:_80!#J:;81!#J:3?!#J:/85Q8>!#J:0f!#53'G!#J?~!#J?7!tJ,H!#JD~!#JD\!to,I!#JIp!t#'!#JN~!#JNtG!#JN%JQ8W!s4%!#JN~!#JN=!w^,K!#JS%K!#JS~!#JS~!#JS~!#JS~!#JSFIO3S;L!#JS'M!#JSAL!#JS~!#JS~!#JS1!z\,NO2S;O!z_$N!#JX~!#JX~!#JX~!#JX+P!#JX2J!#JX284!#JX685!#JX08Q8=!#JX&G!#JXQ!w~,Q!#Ik-R!#J]^G!sp/S!#J],S!#J]4Q!#J]7G!#J]+R!#J]2G!#J]~!#J]7H!#J]~!#J]~!#J]~!#J]RL!#J]~!#J]y!|',T!#Jb~!#Jb~!#Jb~DQ;S!#Jb=U!#JbE!sJ/;JQ;P!#Jb>J!#Jb`7!#Jb<8!#Jb3<!#Jb0!&2C'!$N20!%@C=FQ!-9+%!%@:9!&RN'!%@8,!s-$4!%\4,!&R{2!s/+f2!#L@&!s@'1!&2R'!sI'!%\1~!%\10!tm4!%\/G!sS+!%\-~!%\-W!uF+!%\,&!s7-!&/h&\Q1X!sO1S;VO2!sB7ZO2S;WO2S;XQ8]Q3\Q;V!s+$WQ8^Q3\Q3\!&/H&\!%[sD!w34!&&{&!vm'!%[p~!%[p;;!'fY/!%[J6Q1!,0dnU!$MtO3^O2S;Y!%{G2;Z!%RX1!$d|ETQ4]Q1!,/T&^!%qY&;[!xj%4^Q1Xf1!#Fw2!$eC%!wi&p+02=O!$I5$!#Ex:!%NX~!%NXP!$IA0!%NfH1V!%NfD8:!%Nf@8;O4eg03C]!#7+$O2O6!s$Ag03D>S;\!sl/!&CM%\Q8JO3O4S;]eQ;]g03EK!s?$!tA'EQ9RO3!sU&8;Q!&D61!&DH'!&E-+!sA+!&F-'~!sA3!&Gk+!&HN'v!sJ4!&JV'!&Ke'_!u+,!&E2'!s$AS;^f0O4Q!ur+EQ9RQ;^O4S;_eQ;_g03F_S;`!wO$!&j2&HQ65O2S;a!'?q<4HQ66O2S;bQ68O3S;c!sG6;O2S;dQ6=O3S;e!sG6@O2S;fQ6CO3S;g!sG6EO2S;hQ6HO3S;i!sG6JO2S;jQ6KO3S;k!sG6MO2S;lQ6OO3S;m!sG6QO2S;nQ6TO3S;o!sG6VO2S;pQ6XO3S;q!sG52AO2S;r!&o%%DO1O3S;s!sN6!~n$t!sN&C!sN%uQ3}O2S;vO2S;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;!sN$~O2fWQ;`Q;cQ;~fS!s1$eQ;}fO!s1$gQ;|fK!s1$iQ;{fG!s1$kQ;zfC!s1$mQ;yf?!s1$oQ;xf;!s1$qQ;wf:!s1$sQ;vp+04@!s4$uQ3}p+04?Q1P!$dM$!s$3!u_,!yF$Q!%yQ'H!%yQ~!%yQ,EO!%yQ<DQ!%y\-!%yQO!'~>'!s0$!%yQ$E!%yQ'E!%yQ+<0Q7SO2!|31;b!v&&<0Q7;Q7TO1S<1!sL4d!sL-cQ7SQ7eQ6<O1O2S<2!sT4f!sz1YO1S<3!sL4h!sL1VO1S<4!sL4j!sL1WO1S<5!sL4l!sL1XO1S<6!sL4n!sL-eQ6SO1S<7!sL4p!sL1!t@$8!sL4r!t@02_Q89O1S<!s'$:!sT4t!sT3!sO%;O1S<<!sT&3}O2!s$7S<=eQ<=eg03G:Q<0!}\&HQ5c!%BW$HHS<>O2S<?Q!'|;$<>Q5WQ7SO4Q2HQ!s=/1^Q<1!s=56:Q<2!s=6?Q<3!s=6DQ<4!s=6IQ<5!s=6LQ<6!s=6PQ<7!s=6UQ<8!u-6OQ<:!s=6SQ<<O4Q2LQ<?!|@;S<@O3S<AeQ<AQ;`Q1TQ3FQ1Xp,1!-#Y4!s%~!s%I[O1!s$?S<BO1S<C!sLA!s$CS<DO1S<EO2S<!&6Z&!#d?&67O2S<GQ1XQ67Q!sJ%HO2S<!$iI$TQ5L!v[$!#5k%5xO2S<JO2S<KQ1T!#G{%6[!s+$^!sY&!&SZ1!s{%LO2S<M!tJ0!#6#$F!#3^$NQ!%}@'FO1Q1LQ!ur%OO2S<PO2S<Q!t,'!#Kw0!t,%RO2S<!-&i/!#5f$2S<TQ1X!s3$Q1\O2S<UO2S<V!sQ3DO2S<W!sQ&DQ!tF%XO2S<Y!#;S$<ZO2S<[O2S<!sm$]O2S<^O2S<_O2S<`O2S<aO2S<bO2Q;`Q3FQ<F!&]W5!+3j&<cO1S<d!#hg&wQ<c!s>%e!#RZw!,ab+!#RC5!,Le'!0,G$+02QO!,Lc-!#RF~!#RFH<dQ!v7z<F!#zvC!#OoU!,W~JS!&wt+!{/%f!#OU&<g!#bQG!#z`&4p!#O1$!sl%h!#`p3!,W]+!xM]1!#`G|Q;`Q<IQ<b!s/$GQ<H!xa~<G!xaw!#w5V!''a'2Q12Q3]!#7W&iO2!${[/Q!,he0!#x1Cg03IVS<!,^n$SQ;YO3S<k!$%VN!,^n+Q1UQ<if0O2f1O!,gq%Q2mf1!#WO$<l!$%Y5!z+$D!'t2&2U!#3T~!#3T~!#3TTH!yq~!yq3W!$/XG!,UFR<kQ5_Q!#47'!yDRf1!%7a$!,T{&XQ<lQ<E!y::!yq$!y=$O2!yDb!#4K~;`Q<KQ<aQ;`Q5LQ<J!yX~5L!#=?E5M!'>S'+023!|m~!|m~!|mWJ!|m~!|mX!'<''!#7FKSQ5_Q5{!|ma48!|m&f1Q5x!|l:5L!y<~!y<c!|e%4=Q<`!s/$!xN%!yP|4:!$%LHQ!#|h1!$?w3!%C2A5Q8zO4f5!%C2,5!sI4!%bi'!sM-O!&HL<5!%bx+!sW0!t$,!s+%8!tE3!t&/S<m!{oDU!$%}B!|9::r!%c+:7O6O7S<n!t#Z99Q:XO7S<o!sg[;!%cj$<p!sg[>!%cj$<q!sg,U!$+Cg!%?:Q4]Q1TQ1Wf6O2S<r!s3&8O2S<!#fU$Wf:O2S<t!s3&<O2S<uQ1W!$+3c!&cTc49f5p!%|`&!%|[,O>!vK$!#:U~!#:U~!#:UL4<!#4'h!}yF!#P|J4;!%LV+<v!|'C!}wE!}XE!}9E!|r-<v!|r~!|r<1Xf0!v8$Q<rQ<sQ<tQ<uQ1Xf5!s<$!|X~!|XM4!|X~!|Xj!#=q$6[Q<_!s/$YQ6Z!|l~6Y!#GXE6ZQ6NfO!#GP~!#GP~!#GPS6Z!#GP~!#GPS5_Q4!#V~&S<w!#GS,<w!#G%HS<x!#G+/Xf0!-Eu&1Xf!'_i$!#G+4S<yf0!z@$!xk~!xkY!|4&^Q<^!s/$\Q6]!y#~6\!|4G]Q6BfN!|4~!|4~!|4W]!v3><xQ!yT%\!v3~!v3[!#W<%MQ<]Q;`Q3XQ<L!vG~!-;6,!#mU=!-;<+p+02A!#W=~!#W=~!#W=TLf!$S9]1DQ!'?F,!'<qD!&Q~^!':dF!$bh~!$bh+!'5T,<gO!$a=~!$a=V9DQ1Tf9Q!'3S&9Gf;O2S<z!s3&=O2S<{!s3&?O2S<|Q9M!'2u$<!$w&r!&LJ|!&LA'!}o0!&LH=!+lm$!#ep~!#epTQQ<\!s/$NQ<P!~D~!$$D-TO1!$u#E!#B@k9bQ!-\G3!#q{S1cf0O2S<}f1O2Q!-Zg6!&fH-[O!&fH$!s5,!xp%!#7z~!#7z~!#7zR!$,e'TO1Q<O!$dDM!#3[8!%~f0g03J9!s-&!'W;$cO2Q8pO3Q8t!''uX!&Ea/!&EL$!#aa,!sb':S!&F,+!sa&6Q!&E`&!z\Z:X!#Iv@9@Q5_!-Yt,0Q19O1!$|^+!#:0D!#;8C!&Dq\_Q9<!%|4\`!%|r_aQ!'#u/!$+YLO!#Z[,~O!$h3~!$h3'i2p4__p!'It$p!{YH1Tf6!$Uw%~!#Ng$TQ9Cf8!s0+:!s0+<!s0+>!s0$f@Q1Uf5Q1ef6!&cG%!#OO$6!us$!#<Mo!#<G;!s+$p!#5k%c!#5_+O2!#ZR/4|!#<_UfH!#Zf6!#<S~!#<S`SQ<[Q;`Q3\Q<R!#K/~!#Q]F!#@q,!vd$!#K/~!#K/~!#K/TR!#Zt~!#Zt3!$ai/!$9GQ1Tf1Q;[O2Q!$9D:\!x3f!{]~!{]$VQ<Z!s/$TQ<U!#E2~!$Dv&S!#?O>!{g+!$E=$ZQ1\O2!s0$!#@7$!#Bz~!#Bz~!#BzT!vI$!uu$!#cm~!#cmW!$=&$\!#=8+=0!|T-=0!$'xUXf0Q!1sJ&Xf1!xe%!#I4:!y]$Z!y-~!y-b!|h&YQ3}!s/$WQ<X!|h~!|h+R!|hNY!/0u$+04Y!}K%!|h~!|h~!|h[R!#L_D!|h~!|h<!#J_-`!#J_8<~!|m[b!|m,!#E8/!|m8Y!y3d!#:W~!$iK?!$WZ%g03KKS=1!$iM%I!$iM~!$iM,F!$iM=EQ!$iX-!$iMOF!$iM'F!$iM'F!$iM'F!$iM+=2Q7RO2S=3!$E3$=3Q<E!#Kb&!$\H'=1Q=2Q7TO2S=4!sO&4!sO>UO2S=5!sO&5Q5x!sO;WO2S=6!sO&6!$&c$!sO8XO2S=7!sO&7!#u?'!sO5YO2S=8!sO&8!sO>ZO2S=9!sO&9!uC>]O2S=:!sO&:!#Pz$!sO789O2S=;!sO&;!sx=<!sO$!%qs%=<Q!2/4,!sO2;O2S==!sO&=!tI'!$ia;=>eQ=>eg03LUQ=2Q!$i\$5ZQ1DO2S=?Q5f!+1,%7RQ<EO4S=@Q2HQ!s@0T!s@&A!s@4UQ5xO4S=B!s@4WQ4;O4S=C!s@4XQ1^O4S=D!s@4Y!s@&E!s@4Z!tP&F!s@4]Q<OO4S=G!s@389!sZ&H!s@3<9Q1\O4S=I!s@4;!st&JQ2LQ=?O1S=K!|l9S=LO2S=MeQ=MQ;`!}u$!wq'!}&+H!}&+H!}&+H!}&+HO1Q2`f0O6S=N!x@&NQ1LQ1YO1S=!xH$S=PpB112!$ob$!t2Z!/r_&O6S=Q!t7&Q!yz&S=R!t/%S=S!t2_d!t,%T!t,&T!t,+U!t,'V!t,^5Q!t,%W!t,&W!t,+X!t,'!$gj%=!}{$[O2!#ap$Md!t2,f0O2Q=PepB0123Q;`Q=SQ=[!sO%OBS=\!tT,!sR%R!sR/VQ=!y;$=\!tq,!sM%U!sM/YQ3}!sM'6!sM0X!sM'!#9s+!v12g03P`S=]!#9h%K!#9h~!#9h,H!#9h=G!s1,F!#9hQ!xED!#9h'^!{n%3S=_!xO&_Q!{f%!{c9=]Q=^!{>-3S=!/DL%=`!y0&!s_@d!sZ%!/Q,%=a!sZF!z@$3S=b!sZ&b!sZ1!#7#+S=ceQ=ceg03Qk!x7&J!x7~!x7/G!x7>F!s1,E!x7RG!x7+G!x7+G!x7+G!x7+Q!#6M12`Q=O!s=6!+oo&\!sB6d!s=85Q!s=%!#74,2S=deQ=dQ;`g03S:S=e!%4Y%I!wv$fg03THS=fQ2FQ7tQ2NO4S=gO4S=hQ1TQ!sU3Q!sP&u!sP&iO4S=j!sP?!+YK&7wO3S=kQ4YO4S=lO4S=m!s^EwQ7|O3S=n!s^&oO4S=p!s^E|!%PU'3S=q!sc&rO4S=s!scEf!%LS&O3S=t!sc&uO4S=v!#6=%wO2S=xO2S=yO2S=zO2!%Kh1!%@>&:m!%i?$={!%<`%4Q!$w9$={!$w95!,{:&=|O1S=!+Fg&2wQ=|!s>%~!#dYx!$w9P!#Q{~!#Q{V=}Q!v7J!%m/^={!vC;!%l_,Q1!$wK~!&ne%!/P=W!/Oy,7sO!/OyCp+02V!xV0T!wR-!x\~!x\<!%GR7!%GL2!#:+&!&i?$=^!&iU$>0!&h|%!uy%Q>0!uz,O2eg03UTS>1!sV$tO2eQ2Fp-0Q5i!~u&=gO3g03V_S>2!#3>/a!sG-S>3O4Q!sl%>3O2!%Xo,101eQ=heQ;`Q=jQ=z!%{^+!#?A,!#:I%O2S>4Q!#<I-!'OP-I!sP25!';^$>!0QO$f!&[W$S>7!#3t-!sl+>4!sT&8O2S>9Q1UQ>4!sX&:!|UN!$-nX!u=/V!u=2;!&n$%!$:\^!%fo~!%fo~!%foL:3!#}8~!#}8+!w2F!%fE7VQ!'B~~!'B~31!$3$&]!$3$&!'C5\]O1fzp!0-E&Gp!/|n&Sp+04TOAS>!-#P$!#;:~!#;:MS>=!#;=~!#;=,!#60$!vC%X!}l2>!#3B%?!#;`E!$'kE!+9B:SO2!$4:6S>@!$F&+x!$F&d!&%P~!&%PN!#iQ:!$o>8>O6Q9~O7S>A!#?'I1!#?'/S>B!$Fr~!$Fr3B!$1kL!$F{+1UQ:u!'mN&>CQ<zQ<{Q<|Q1TfA!$1V$!+Rv%>D!sS$b!#@n0!#48f!$FzA!s+$!$1Y2`!$1Y1!'l^_`!$$m$!'PY+Jp!'P^%2Vp+04WOCS>!/[O$!#C8~!#C8b!#?n$1VO2S>FQ6eQ>4O1S>G!#CE8dO2S>!'iE%>IO2S>J!#CK&H!sk$!#41%KO2e!#B[%7u!#CI6iO3Q!#CD:iO3S>L!#CD+L!#CD5j!#CD$mQ=yQ!%NL$!#Aw$!#B5%wO2S>M!#E$%!u?&!#RS$2S>NQ!/|8%3WiS>O!tS+1RQ>8O!#bY'O4!'S6$>PO2!#8+~!#8+-!w8->>!w,&Q!#GO+>!u8&R!&:R~!&:R~!&:R~!&:Ru!'~FC}!#Oh0!&9o~!&9or:>Q1U!'$B~!'$BB!'|il`O1f}!#73D!#5i$!#73~!#73_Q;`Q>NQ>P!#Oa}>N!#\I=!%4A3!$On$!~q,!$O2?mQ4QQ:z!{q&!{a;!tP$!s1$!#I1~!#I1Mg03XiS>T!#8T'>8!#fj'!#IL~!#IL5>!&>{,!}L$!#I>j!#Hh~!#Hh~!#HhA!#H1J!&Ju%2Q6x!&%2%!#`A+!#H9~!#H9a!#H#-!#Gn$2vQ:c!y:2!#G{~!#G{8Q!#FT~!#FTfQ5Og03Z>S>U!~%+!,1W'Q1!&@/+!&H/+>V!,Z2+>UQ2wQ1Ug03ZX!#rV+!sZ&6g!s96O<!#7Z~V!#7Zz!&E'$6x!#7ZCV!#7Z~!#7ZTO4S>WQ1=!#GV%>6!-Zz-2vQ>6Q2w!xa+1S>X!#{+$p+03Tf1g03[:S>Y!se&!#d7-J!#YI1Z!#HR%[Q!-r8$!s;$\O2S>]Q1XQ>\!t=$[Q>XO2S>^O2S>_!#K7$!sG2!z%+!#Ru$`Q8]Q>]Q>_!sO4!&:H,!sZ&1S>aO2S>bO2Q8_Q>]O1!&:{@>\Q>\!&:o%!t|%cQ>^Q>b!,A#82v!,A#D!sJ$Q1!,A#62v!xf%!,A#2S>d!v9$[!tX'[O2Q>XQ>aQ!,A,M8e!|~8S>eOBO<O6f0O4Q>`!#wd5!0sD$2S>fO1S>g!#Mp&wQ>f!s>%h!#j|x!yk%!#Ex&!yN%@O2S>i!zb%>iQ3Y!xu%j!#k#H!wz6!vW&!'mC9!#`8%U!#`88O3S>k!%Q/K8!+r;%8O2O4f8!%Pr&zf8!$m^/!+5b24!sO'w!sO1!'msE!t2+~!sa3O4S>l!$JjZ!#>aD!s+&!'mC$jO2S>m!+^]$>n!+OH$>oQ!+_g-!szA5!'-I$!sz$>oQ6x!$o?M!#QF:rQ!,=4]93!$o9_9!$o9__Q!+qp~QQ>m!w[H>m!x0$<Q1!'r}$>O3S>p!w^6!y[WS!y4Z4SQ>p!y4-!#Ek+S>q!#Epfi2q4__x!sX%q!s+$!'n8W1D!#;z-f3f0O2S>r!#;k%s!%q~$X!&t[$>s!#;;0Q!+UP$9!s0+;!s0+=!s0+?!#`<'1c!$rn$Uf8!#gs%!s?%!+98$!+t&$2vf6Q!+V,$!#G/BS>t!#G2Wq!#G8:!%MvP!#WN'!#Wk,!#8h$GO2!#8{'fE!#Wk'!#Wf3BS>u!xe$!#Bb~!#BbMi2r3Hx!s{%r!#>7%!-v>%O8!$VS,!#gG-!#cC$v!#em,!#eb&Q!#e]1IO1g03[aS>wQ2mQ7!'ny%!#ej&O2O2e!#gf1=kO4!#h64l!#h6=lO3S>x!#h6+x!#h65m!#h6$pQ=x!#h6%!#?,$>M!#el+4!'/I$>y!#h>1w!s>&z!uZ9M!#h95{!#h9~!#h98>RO!#h--!u$$!'jC~!'jC~!'jC~!'jCv!'i`B;=!#h-~!#h-~TQ;1Q1U!'F6~!'F6C!#fo~!#fokzQ>{!#V;~z!#V;z:zQ4QQ;:!#V;Cz!+^b~!+^bU!#fj-M!#Pk'!$;u~!$;u%>;!'}\%!$;]~!$;]~!$;]~!$;],!%9o~!%9o,!w2F!$;]9!'i_~!'i_1!$:F~!$:FT!#ou~!#ou4R!#ou~!#ou~!#ou~!#ouk}!#ou~!#ou~!#ou-;6!#ou~!#ou~!#ou~!#ou1!#jJ-2vQ>5!#NG%}!#jU2}Q!#jH1Q!#jC->Z!s^&~!#g{$?0!#i/,~!#iy$?1O2S?!#Lr%!sG2!#iy0?3Q8]Q?0Q?2!sO3>aO2S?4!#id$?0!#idH>cQ?1Q?4!#iY_>d!tN$~!#i$&~!#i$'!#h=/?3Q>gQ!#gfy!#g;c!#fZ,!#d[~>n!+6v$?5!#^4Y?5!#dB9!#^2h!s+$!#^&i>r!{a%?6!#]y/?6!#]y1!#\SrQ!#[:~!#[:T!s+$!#[3>!#VP%v!#VP+!'j5%?7!#[;-!#X_9vO1Q!#[6%|!#GP$!#[6?n!#[66o!#[6=oO3S?8!#[6'?8!#[65p!#[6$sQ=w!#[60y!#[6/!'?z'?9!#[;1|!sC/:!u_9y!#[@4?;!#[@~!#[@9|!#[@/!u,,!'{N~!'{N~!'{N~!'{Nv!'zkCL!#[E~!#[E~TQ;@Q1U!'V{~!'V{C!#[E~!#[Ej?:Q?;!#Vz}?:!#[Ez;:Q4QQ;I!#[EB?:!#[E~!#[Eay!#[E~!#[E6|!#[E~!#[E~!#[E~!#[E0;>!#[E~!#[EgE!#[E~!#[E~!#[E~!#[Es|!#[E~!#[E~!#[E~!#[Ej;=!#[E~!#[E~!#[E/E!#[E~!#[E~!#[E~!#[ED|O2S?=!#[E1?=!#[EC!s^$>!#[E%?!#ZS+?>!#[E%@O2S?A!#[E%!sG1!#[E1BQ8]Q??Q?A!sO3!#[E$C!#[E%?!#[EL@Q?C!#[Eb?>Q?>!#[E%?>!#[E9B!#[E~!#[E~!#[Ep;:O3S?D!#[EZD!#[E~!#[Es!{a$E!#[E0E!#[E~!#[E~!#[E~Q?7!#[E/!#VU+F!#Xy,!#Xi9?7!#[J+!%HE%7|!#[OBq!#[O6r!#[O=rO3S?G!#[O+G!#[O5s!#[O$vQ3}!%=5%!%<u+T!#IK,5!uX/HO2Q>7!#[S+!%JX+2S?I!uh3J!uh$H!uh+1V!+6],1S?J!uk-!w4$4!#]%/?9O2Q>!&4Y%!t+5!vn%9!#\Y5K!#\Y~!#\Y8?<O2Q>?!#\A~!#\A~!#\A~!#\AqMQ>B!#[o~!#[otOQ1UQ:<!#[o~!#[o~!#[o~!#[o,IQ?K!#[o~I!#[o{IQ4!,PK,!#[o<I!#[o~!#[o`?9!#[o~!#[o6!+H5+!#[t~!#[t~!#[t~!#[t,M!#[t~!#[tgT!#[t~!#[t~!#[t~!#[tr?<!#[t~!#[t~!#[t~!#[tkL!#[t~!#[t~!#[t/T!#[t~!#[t~!#[t~!#[t=?H!#[i2H!#[iC!#L{+L!#[n%M!#Z|,L!#[n%NO2S?O!#L%%!sG1!#[n1PQ8]Q?MQ?O!sO3!#[n$Q!#[n%M!#[nLNQ?Q!#[ncLQ?L!#[n&L!#[n9P!#[n~!#[n~!#[nqIO3S?R!#[nZR!#[n~!#[ns!{f,S!#[s0S!#[s~!#[s~!#[ss>FQ!%U6'!#Uw'FO2Q>K!#Ws@FO1Q!#Xd/!#[Q3t!#[Q6u!#[Q=uO3S?T!#[Q+T!#[Q5ve!&F81g03\A!sv/!&=w$!sy$O2S?UQ=gQ2HQ?UQ=i!s/'l!s/'o!s/'r!s/'uQ2LQ?U!&,10S?VO4S?WeQ?Wg03]Pp,2fxQ1ig03^bS?!%8i$!s%~!s%3<;O1S?YO1!s$iS?ZQ2HQ!-DC%!s/~!s/'LQ!2l^$!s$9S?[Q2HQ1?Q<>O1Q9TQ<>Q7[O2!s<6^!s<78:!%/J$!s<&!t8'S?\Q<@Q=LQ?Vp+04LQ!&4>~!zP$O!&4><H!s1,G!&4>BS?]Q7!&4?,!3p$'!s0$!&4?$I!&4?'I!&4?%Q1~!0-+%JQ21g03`8Q7eQ22O1S?!|8$<>Q7;!%AL%!s4%eQ2>!s4+<!s=+;Q5QO!s4/R!s40S!s40T!s40U!s4,S!s~'<!s/&8:!s/'3!sJ'[!s8'7!s/'6!ss,7A!t%/7B!s40C!u-,:!s=-E!sK0F!sK,2!s/'!tJ'<4!s/'5!s/'!tJ'<!t\'<8!ss-N!t%0O!s40P!s40!v[$L!zL%3!s$aS?_Q2Hg03aGS?`g03bSS?a!&54-2!#Xn$g03c_S?bQ7bQ6FQ7kQ<:Q82O2S?cO2Q5WO!+6`%?`Q!sg&|!sb'Q?c!sB3!%A|'Q?bQ<:!sf8!%G7+!+5s$LQ?`!uh,S?dQ?YQ!&:y$!&M}'!&Ml'!&M['!&MJ'!&M9'!&M$'!&Lo'!&L^'!&LM'!&L<'=JQ!&<v41LQ12Q<D!#5E$e!&='<!sB8d!s=85Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=86z!s=87<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9!zB&!&TU:!s$c!t>$fQ7t!s/'u!s/&=k!s/'n!s/'q!s/'tQ2LQ=f!~X/f!ss'!#B{$=fO2S?gQ!&B~$!t/%7uO!#39$!1z-$?f!sU&!s%%<>Q1DO2S?hQ5ZO2S?iQ<>O2S?jQ5fQ!s4$!s/$hQ5ZQ5f!sV%!/sq$O4!+Y-$8!+C7%!sYD6b!sY'7^!sYJ4}!sY+[!u=&j!uv+9S?kQ;^Q4>Q5cg03dmS?lQ4C!+W0$2S?m!s{$!s9+Q!sU$O4S?nO2Q1IQ?mg03f<Q1iQ?XQ?ZQ4YQ?[Q?\g03gCQ1~!#@f%!%Le$?]O2Q?VO5Q!+X;&8Q?nO3dQ4Zg03hUS?oQ16f0O1Q16f1O1Q1!+J7$6f2O1f1f0!+\O'5jf3f2O2!s/%1O2O3S?p!#ME$!sI,!+1,$!s/$0O2!sc&6f3O1!sA$!+yd%S?qQ?p!sB&4O1!t$$!-[s+i3!1FO%3f0!#M'/!s-%0i2s2b!#L3$si2t2b!+{x$t!s+$XS?rQ!uM4?!#Na$s!s+$t!s+$XS?sf0Q1<Q20Q1RQ1~O1S?t!/Ce&~O!1&G&5j!sK%!uO$Q1<Q?tO2O3d!2ZM%I!5ni$!u#$L!0Is,Tg03iWS?u!&RY%M!&RY~!&RY,J!s6+!#EA4IQ!#EL-!&RYOJ!#E@'J!#E@'J!#E@'J!&Wj+?vg03jbQ?kO1S?w!yY%TQ2E!#PN%!5_,$3klg03m:Q<@g03nHO2Q?wO2O2Q2NO3S?x!wC$=Q1J!/+H%?y!+[M%O!0KM4!w3%oQS?z!#Oh%KQ?vQ?kO4!0N74M!#G1%K!0N7$!s@&f0!+Rf%?vg040[!u5&{O2O1g041cS?|Q?!uv$Kg0430!sG&}O!0Xa$!0Z[&!zB$2O!0T@-TQ!xr+N!xr~!xr/K!xr>J!x}0!xrPK!xr+K!xr+K!xr+K!xr-~Q!xh0!x=+!x4+P!x48Q!x/+LQ?~!x/:!3<3%4L!x/:~Q!w}%Q?|Q?~!ss&!wn9!0TZIP!t@&N!si$S@0!0T]ZO!0T]'M!tf$!0T]K!5K{$!s>,!0T]&!4>Y$!0T]7R!|E$@1O!0T`Q!zp1P!zp~!zp/M!zp>L!s1,K!zpR!4=A'!s0$!zp%M!zp+M!zp,@2!zp=!vb3!zg0NQ@2!zg/@0!zP4@2!zP-@2!s\%!zP4!w=0Q!w=~!w=/N!w=>M!wH0!w=PN!w=+N!w=+N!w=+N!w=-3Q?wf1!w=5!{,+S!#3/AOQ@3!#3/9Q!}m&O!#3/01!w]'3!w]/3!sP%!w]2!#3#IT!t8&R!#3#%4!#3#ZS!#3#'Qp+04P!#3#KP!#3#9O!#3#<!/1?$@5!#3#Q!zb+S!zb~!zb/P!zb>O!s1,N!zbRP!zb+P!zb+P!zb+P!&l:+?wf3!z_51Jf!$~w$!v_3!z\0R!vJ&T!vJ~!vJ/Q!vJ>P!vU0!vJP!4Fs'!s0$!vJ%Q!vJ+Q!~--6!#5b/4!}'+4!}''6!}'/!se$R!}'5!w147!#qn$!zv$W!~pBS!w:&U!w:~!w:/R!w:>Q!wE0!w:PR!w:+R!w:+R!w:+R!w:-7!#5V9U!#4D%S!#5V05!wQ'7!wQ/7!sP%!wQ0!#5TIX!t6&V!#5T%8!#5TZW!#5T'Up+04T!#5TKT!#5T9S!#5T<Z!y\5!#5QC!zS29!zS-Y!zSBV!zS&X!zS~!zS/U!zS>T!s1,S!zSRU!zS+U!zS+U!zS+U!zS-9!~g08!z<+8!z<'9!z</9!vB%!z<2!v^-W!v^&Y!v^~!v^/V!v^>U!vi0!v^PV!v^+V!v^+V!v^+V!v^-:!~3:Y!|{&W!~319!vu':!vu/:!sP%!vu-!~1J\!t4&Z!~1&;!~1[[!~1+Yp+04X!~1LX!~1:W!~1=^!~1V!yw+Y!yw&[!yw~!yw/X!yw>W!s1,V!ywRX!yw+X!yw+X!yw+X!#@d,!}T-;!y]+<!y]&!v&%\!v&~!v&/Y!v&>X!v50!v&P!32''!s0$!v&%Y!v&+Y!|{-<!|C/<p!{_$!|C0!|-3]!|-&!5hI$S@=!v`+=Q1R!#|H$@>g0449S@?Q!s%'!sY%!,Bj$!&8n'ZO!&8n/@@!%u-%g045AS@A!#t@&!u'%2O3!sg&@@!%AG%Q!sJ,g046>S@B!sR$!0U8%5WO2S@!37O$!sb/|!sb2Q:!s]&!$5F+@D!sZ2!$cQ+!s_/@BQ5~Q@!0S}$^Q6FO2S@EO2Q!tD+!vf%S@F!$<l+!z9%!vW2!z9+]!z9~!z9/Z!z9>Y!zD0!z9P!34E'!s0$!z9%Z!z9+Z!z9-GQ?^!z9+!#61$Q?d!z9>!4]]%4\!#8O0>Q@>Q!z%2\!z%3[!z%2!&eL$!x;0!tn%!xd-H!y|5Q!yw%ZQ!yl3H!yl<!$Dt-@I!sZ2!yl@IQ!ya7!#83$ef0O1Q@FQ?rQ!#l<'3Q@!$x<&!#e`$!#l4-3!#l4'@>!#l4/!#C]&K!sM$2!6Z,&<!sj$dO3Q@>O3Q8LQ1=Q@>!sQ$!w`3!396%4^!w`1@f0!w_3^!w_3]!w_2J!w_9\!vW/J!w_<\!w_4J!w_<\!w_/K!sZ2!w_@K!w_:012ef1Q23f0O6!vD5_!vD&]!vD1?!x#$!vE1]!vE3\!vE2L!vE9[!u=/L!vE<[!vE4L!vE<[!vE/M!sZ2!vE@M!vE9!'pa$!#B'P_!yR$!yF%<g046[S@!2-0^p+04`!t#,!w10^!w10!&74$@OQ2m!sF-1cO2S@P!t_$!s'$f!3Yv54^O1!vU%QO1S@R!$dB&wQ@Q!s>%S!$eQx!,d/$!uI-l!uI5!sF$!#8f'm!sO-!uR%TO2!,d`?!$JK$!$jj3:!%{uI2Q8!-$0&5=Q!,/%'5>O3S@U!/,&,!$M$D!tY&!ul-f0!#`o$V!u`'f1Q2mf0!+-a&3pB!$Kl+!/D_,!u{%5!{8$!t6$!$bZ~!$bZN@RQ!yB{!$Ky&@!'Ym%@TQ1!'9dA!xjF!$S~O!/t-H5?!$S;'S@W!$y0B!swAPQ4QQ@U!$TlG@UQ5_!tL/!$TVH!zT'TQ<}!'?c$5AO2O2S@X!w;,2m!3^Y&@!0ln%@YQ5BO!$y0-!zg/!+4P153!#8D$jO!'K:~!'K:T!#?i$5~p+04]!'Y|%!#?s&!s;&@CO2S@ZQ@ZO3eOG!#8^R`!#;n%_Q1RQ@O!#;N3]O2O3g0480S@[p+04^g049VS@\Q1Dg04:nS@]!#7s&@Pg04<SS@!#9W%1O!2u[$!#9Xca!tt&`!#=d2_!#=d1_!#=d8^O2O3S@`Q!u:%_Q!u5$Q!u0%_!#7^-_!#7^%Q!u:%^!u:%S@aQ2vQ@_!%kv$@b!sW15nO2S@c!#>R%^!wZ&dQ@d!#:l7!4rm%S@eO1S@f!#:l,e!s>%g!#:l~!#:l,m!#:l1w!#:l:m!u[+h!#:l~Q:}!#:l9qO3S@i!#:l_@V!uW'!#:c&5n!#:cF4!#:c~!#:cXfQ!y9{!#:c'h!#6D%h!#:c|!#9rhi!#9rHi!#9r^!#9`3!{r%j!vB&j!#9`N4!#4@$k!#9`~!#9`]!#4r'=OO2!#9h2Q@d!#52%kQ@k!#9fWaQ@?Q@`Q1RQ@b!#L[1dO2O3Q@[Q@a!#7G'Q@aO1Q@cQ@^Q@d!#9Hlb!#P1+a!#9K2`!#9K1l!#9K8_!#O%-l!#P1;_!vQ&m!#9z$n!uW$[!t6$!#9}/`!#6o-`!#9}0_!#9}&o!v7-o!sW35n!sW$Q@m!sU'p!tj'|O2S@q!t-2^O2S@r!#QT%_!#QT-sQ@s!#:Y7!5+O%S@tO1S@u!#:Y,t!s>%v!#:Y~!#:Y,n!#:Y1|!#:Y:n!u`+w!#:Y~Q;=!#:Y84kO3S@x!#:Yc|!#N>0^!#:YF5!#:Y~!#:YXuQ!y9{!#:Y'w!#7=%w!#:Y~!#:Yfx!#:YHx!#:Yo!{r%y!vB&y!#:YN5!#5N$l!#:Y~!#:Y_s!#:O4s!#6|%zQ@z!#:OW!#8w$nQ1RQ@q!#8-1s!#:O'p!#7>,pO1Q@rQ@^Q@s!#:Olc!#c]/b!#:R2a!#:R1{!#:R8`!#:R-{!#:R;`!vT&|!sU2!#c`9`!#92-}!#;-$~!#;-$!#;1%a!#;1/a!#7G-a!#;10`!#:Z%A0!vq,A0!sW3!#;1'|!sU'1!sU-1!t-4^!sU&}!sU'2!uI'!u/+A3!sZ2!%&u&SA4!#e_&}!#e_+SA5QA5!#;k7a!#;k%A6O1SA7!#;k+A6!s>%8!#;k~!#;k,!44o1!ub+!#;p8o!uk19!#;u~Q;L!#;u86xO3SA:!#;uc!ua-!#;z'!%06,!#<#A6!#<#~!#<#WA7Q!yM{!#8m&A!+GT%A9!#<#~!#<#eA:!#<#GA:!#<#p!|%,!+I{%A;!#<+N6!#7$$m!#O_~!#O_`!#59%1LQ<!1,'$!#Oj7A5!#5V%<QA<!#<AW!#:i$~Q1RQA3!#9F0A5!#<A&A2!#7w,2O1QA4Q@^QA5!#<A&g04=iSA=!$9BFg!#y#%e!#y#$!$9?Yf!$9?'d!u=$!$9?Kc!$9?9b!$9?<i!$9?PfEQA=!uw>!5S4%4d!#{x0FQ!7O-'!v0X!5SE'4c!uF%!v0&!7O/;F!2p+0fFQ28O2SA>Q2:!vA/!sA%<O2SA?Q2?!sA5AO2!vc0!sE2C!sE+!5T?41JfH!$G],!5TEI!$#?2c!#B`2b!#B`0A@!#B`8a!#B1,A@!#B`;a!|s&A!sU2!#B`9a!#@W-B!sZ2!$#B>AB!#@a-CO2O3SADQ;`!yZ5!2b{%4c!yZ1EQ23QAD!y[]d!sd$!y\$b!v@&SAEO<SAF!yb@EO5SAG!xh0E!ye&H!ye$SAI!sD3!yh$J!yh$SAK!sD3AO2SAL!yO/SAM!sK3!vG$N!sK&`!sK%O!yw3G!yw-!2dQ5SAPO2SAQO2SARO2SASO2SATO2SAUO2f5Q;`QAFQAUg04>C!vlU!#HI&!#HL%b!#HL/b!#C{-b!#HL0aO1O4SAVO2SAW!#7#,W!sZ35nO2SAXQ@^QAAO1SAY!#G~$Z!s[-Z!t74^O2SA[!s[$BO1SA\!s[%]!s[-]!s[4!#<f+^!s`$CO1SA_!s`%`QAEf0Q8LQ1C!ui&!u-+AVQAXQAYO4SA!yj$!u}+!sE%aQA[QA\O4SAcQA^QA_O4SAdO2SAeQ1C!x;$Cf0!vb&c!sc0!s+0!vt$c!u-/c!vt1b!vt%f!sG1!va%gQ@^g04?WSAh!wr%5WO!&$$$!su1!vZ$i!sT%@7SAj!t$'1SAk!sT4!vS,l!vS$hQ47Q!sZ-!t4&SAm!vg%nO3i2u1!%^Q$uSAo!vr,AWQ!v4%pQ!s=-!tz%AdO2!s<'D!t-&aO!-n/'C!v[>AfQ!us$!#5G%b!$4M$!vG$qQ!u_$f0!u}$!u8%@BQ5~f0!$4x,1O4O2QAnO!-o0'!tS%A!tLA!t+%AkO4SAr!t'/!v=,!t33SAs!u?F!t}'!t'%QAlQ!v{%!tn2@B!wQ,!2Gv$At!t:$!u,,!t=4!tw'!t1%!sy4!u2+a!u2&SAu!stFQ@Bf0!u]-!s|+4>!xR/!|C5@^!u61vO4Q!}S%@BQAu!sy/2QAtg04@U!sX/O6QAhQAt!$J6$Awg04B0SAx!s9%!#SX5b!#SX&yO!3>k,AyO1!3>k'!#M'p6p!%zVz!#L1$!3?2D6p!%zV~!%zVTSAzO3!x#$!x5$!x%&{QAx!s6'Q!sH&!#?x%g04BY!#47'1O2g04C6!xr'6QApg04CYSA|!y}%AVQAd!t1%eQA|QAW!z+$!s9%!#8%%bQAcO2!#3|%|!s6%!sI'!{S&`!zv8!z|&VQ!#:Q%{!}a%[Q!zz-Aw!{m'SA}eQ!s&'!s~+AEO3eO?Q;`QAGQATg04E;!#@&8p+04efEQ2Mp+04^f=Q4ZO:!s`$IQASg04FVSA~Q1=QAHQ!$Q'-e!$Q'~!$Q',bO!$Q'<a!s1,`!$Q'Q!4GZ'!s0$!$Q'$b!$Q''!4IG$77O4SB0g04G4SB1Q?_Q28O2O2O1Q2:fAQ28O!-zV$=Q2:O2SB2O6QAI!$Lh%2:Q1=!#BH$f0Q2:!$If&QB!#Q[$!sH$2:O3eQA>f0O6i2v1!0@~$v!wH$KQARQ!wC&J!wC&B0Q!tX&<!tX&1RQ2>O1SB3fAQ2<!t`+B3O2!z+&!sf$B3!$NR'B3!th0?!th+!$P%,B3Q2?!$P%&>O!$P%0B!$P%+2?O!$P%5!sd$!uP$?f0O6!uK-MQAQ!tU&!#EL$e!#M:%!t_,!#ME,!tf%p+04]QALf=Q2AQ4>!%:y$Q2AQ2M!#Lk%6!t'$OQAP!t'3C!t'7a!t'1\QANf=Q2C!t'-C!t'/2EQ2Of?f1g04H>f1Q2MQ2MQ4Zf0O5O2i2w2Hr!sv$w!s+$0O!,'k3i2x4HDI!#5D$xi2y4HDI!/+c$y!s:%!s2/i2z3Hms!s3$z!vy%i2{4__rc!s4${!t5$zi2|4Hinv!s4$|!#6a&111000!,-I00!sh$}3Hf!tv%}!sSE~2H!7t#$~!sRC!s+$2!#80'!sL-123000i301epB2130i314Hsok!s4$1i323Hfb!s3$2i333Hv!s3%3i345Hpin!uy$34i354Hsc!vN$35i364Hsc!vj$36i374Wlb!sP%7i383A15!s3$8i392C!sM%9!s+%i3:3C4!s9%:i3;3C1!z]$3!#:]$!-&N$?i3<3P27pB013<i3=3P26!s3$=!v%B?i3>3P25!sS$>!v07!sS1?3P24!sS$?!t$E@3P2!zt$3@!sSEA3P22!sS$A!tUEB2P9!sR$B!t#EC2P!s~%C!s~ED2P8!sR$D!sR?!w8%E2UW!wP$Ei3F3UPV!s3$Fi3G3UHD!s3$Gi3H2UI!s2$Hi3I4UPV2!s4$Ii3J4UHD!s4%Ji3K2UO!s2$Ki3L4UPB!yQ%Li3M4UST8!s4$Mi3N4UST!sB%Ni3O3US!s3%Oi3P3US!sN%Pi3Q3MZm!s3$Qi3R1T!s1$Ri3S3MH!s>%S!s9'T3MP!s9%!sL+U3MW!s9%U!s9'V3_H!w:%Vi3W3HG!|z$3Wi3X3_H!vT%X!w$EY3_H!zf%Y!sSEZ3_H!{-%Z!sSE[3_H!{-%[!sSC!sF+0!ss;\3_H!{N%\!sSE]3_H!{N%]!sSE^3_!2b5$3^!sSE_3_!5'Q$3_!uwE`3_!5EQ$3`!sSEa2_H!sR$a!{PEb3Hfl!xv$bi3c4RODP!s4$ci3d4ROD!y`%d!s:%!s2%i3e3HIN!t0$ei3f4HOUT!s4$f!ulEg5Hstrm!sU$g!uAEh3HPB!sS$h!sSEi3HHD!sS$i!sSEj3HPV!sS$j!sSEk2HW!sR$k!sREl2HS!sR$l!sREm3Hsp!sS$m!sS=i3n2RF!wB$ni3o2Ch!s2$oi3p2Cp!s2$pi3q2Cw!s2$qi3r3Hol!s}$ri3s3Hao!s3$s!weEt4Eout!sT$t!sTEu3Ein!sS$u!ubEv2Lh!sR$v!sREw2L!v5%w!sREx2Lw!sR$x!{TEy4HGO!#5`$yi3z3HR!s3%zi3{2HC!sm${!s+$]i3|2MF!s2$|!tSC!sL$^!sLH!~JF}3HR!tY%}!sSC!wiC!sl$`!sLHa!x]E~2Zs!sR$~!sxHo!v/Hp!sLHq!xJC!v{%i402MPpB0140!w/D412M!}`$41!tRH!#6xD423Hpb!sy$2!syHa!syE33Har!sy$3!sSE43Hsc!sS$4!sS'1!{s;454El!2/u$45i463Eh!s3%6!xxD473Ew!sS%7!sS=i483HS3!sM$8i493HRZ!s3$9!t/E:2HB!sR$:!u>+0!u>;;2Hp!sR$;i4<3Hlf!s3$<i4=2Hl!s2$=i4>3P2!t+$4>i4?3P18!s3$?i4@3HRG!s3$@i4A3HDI!s3$Ai4B4left!s4$Bi4C3len!s3$Ci4D1X!s1$D!u#$Wi4E2m1!s8$Ei4F4reg!v=%Fo").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x224: left == 0 ? +0x2e8 : s5 = min(len, left), memcpy(next_out, window + block_start, s5) ret +0x284
   (s4 := zext32 s5) *)
(* ------------------------------------------------------------------ *)

Definition b4_L (len left : Z) : Z := if len <? left then len else left.

(* zlib 1.4 (                  ): left is in s1 (1.3.1: s4) and the copy length min(len, left) in s4 only
   (1.3.1: s5, then s4) *)
Lemma b4_zero : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P9. open_di HDI. open_hregs HRG.
  run_open 4%nat [true] NoReads [(9, ELit 0)] NoBounds (@nil Z) X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b4_copy : forall regs m1 m X len left,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 9 = zw left ->
  0 <= len < 65536 -> 0 < left < 2 ^ 31 -> 0 <= ds_block_start X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 18 = zw len /\ getr R 20 = zw (b4_L len left)
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (W + ds_block_start X)
    /\ getr R 12 = zw (b4_L len left) /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x288)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 20]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflStored6u_2 ()) [] "#4@xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1CQ1Cg0062S1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007AS1Eg008bS1Ff4f3f2O<g00:@S1G!s]%!sT$5flush!s\$f6O5g00;WS1H!tw%<1S1If7g00=8S1JQ!v%$=[S1K!uo$1Q!uk%L!u9%Mg00>9S1Ng00>US1OQ15Q1MO2dO3O2g00?8S1Pf3O1O3Q!t1$Q1If8Q!t#$Q1KQ1LO1S1QQ1NQ!sc&Q!sc&Q!s^'g00@BS1Rg00@]S1Sg00A9S1Tf5O2S1Ug00AWS1Vf!sv%2!s%@;!u,%WO1S1XO1!s$'S1YO1S1ZO1S1[O1S1\O2O2Q1RQ1VQ!t8%Q1Vf5g00B3S1]!t8'!xu&^!s6$1!s%-!s?&_O1S1`O1S1aO1S1bO2S1c!t%+SQ1Tg04IOS1df8O1!t3$Q!s2%Q!sN%f6Q!xlHQ1EQ1Ff;f:f9O<Q!vK$F3S1eg00G:S1f!v:41!v=71!s/1!u?,gO1S1hO1S1i!vT,O1S1jO1S1k!s:/O1S1l!t=71Q!sO5m!tf:1Q1j!sR1O1S1ng00HL!uy=O6S1o!vF1g00D1S!s-%NS1q!sV$O1!tE$!{/$rO2S1sf;f:O;!vV%I[S1t!w:M<f;g00JjS1uf:O1g00LJS1v!s2&MhS1w!s2&OFS1xf:O1O?!xn$H!~@%PdS1yf:O1Q1y!tm&O3!sG/RDS1z!sG%z!sG-HQ1CQ1q!s?%!uO'O3O2O2!}1$SgS1{Q1>!s%$Rg00TAS1|Q1fg00UJS1}p,2fxf?!}C$<!|K71!s87!{0$~!w[+20!wn421Q1NO3S22f=g00VQS23O5Q!t?'0!t?41!s%4!s>/!tW+gO1S24O1S25!tB3!tN16!tN&7f=Q23O5!vm&!#5Z:0O5S28!w8'=Q1I!tr&5Q1M!sq&9O2S2:Q1Pf;!we/!sS1!uG+!ts$;O1S2<O!v''=O2S2>Q1Pg04K4S2?!z2$2O1S2@!sw=2;!sg+AO2S2B!sg$1BBS2Cg01HXS2D!zV$O1g01B_S2Eg01C?S2F!yS$1C_S2GQ1xf<!v<$2!s&&!u8=1!u5&H!tG+IO2S2JQ1PQ2Cg00jlS2Kp,1pO1Q1d!s~$!sx@24!sp+LO2S2MQ!ug?13!sT+NO2!zZ7!y>-!z;7O!sd&PO3S2QQ16Q15O1S2RQ1Hg00ZKS2Sg00ZkS2Tf0g00\8S2UQ2RQ2NQ!s/&A!s/'I!s/'L!s/&!tv,h!tv&!s?42Q1_O1S2V!sG;`!s?12=g00\XS2WQ2R!}x$!s$0S2X!~,$]8S2YO3S2Z!vV,2f1O2S2[Q1IfAf1O2O3!#?5$i201rpB1120!~n%!s$,i211RpB0121O2f0Q1eQ1fQ1lQ1mQ1nQ!#6?2Q1sf=f<O;!ww$!#5nM?f>Q1uf=O1Q1v!s,%w!s,%xf=!#5Z/Q1y!s?%!#5U5Q1z!sB%!#5P6=!#5P6!tvS@f?Q1uf>!tv%!s,$w!s,%xf>!tv4>!tv>>!tv;>!tv5Q!#7A,Q1|!wI$!#5v%CQ22fAQ!#62127!s:&!tC%!#4^-!#4F$?!}:12>!}g$?f?f>!#3l$\!sE0B!~-%Q!#3E'Q2EQ2FQ1CQ!#36$@!#36:!~i'Q!~d/@!sN6MQ!tB'2Q!{O$!zx'!zo%E!zo/!zj9!ze/!xANBfAQ1uf@!xA%!s,$w!s,%!uM%!xA1A!xA>A!xA;A!xA7!s{-B!s{>B!s{;B!s{3!y<>GQ22fE!y<6E!y<@C!y<:CfB!y<%]!y<QD!y<PD!y<9]!y<>I!y<Q!wF'D!wF>E!wF;E!wF5!s]-F!s];F!s]1!w{>KQ22fI!w{6I!w{@G!w{:GfF!w{%^!w{QH!w{PH!w{9^!w{>M!w{WzfH!w$;I!w$1g00]X!#:TCKfJf=!#L{&^cS2_!sY/fK!sR'fJO8!sK%`4S2`Q1f!sB%fJO4!s>%aDS2afJO1!s5%baS2b!sM'p!sM,d0S2c!tY+fK!v?$g00e=S2d!sz%g00fGS2e!vZ&dfKg00gUS2f!w6'sO3!#T7$hhS2g!uy$A!sw&0O1g00iAS2hQ1@O1S2iO3O1S2jQ!sP'!w@$1Q!s?%!#>I&21x!wJ$!wH2!tP$!v21!#Mr'fK!v2$Q!v,%!s=$fK!u^$Q2afK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!|t>PQ22fN!|t6N!|t@L!|t:LfK!|t%k!|tQM!|tPM!|t9k!|t>R!|tP!xY2N!xY+M!xY/O!xY$N!xY+N!xY/O!sV$N!xY5O!xH+O!xY3O!xYAQ!xYH!tl'P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!zE>TQ22fR!zE6R!zE@P!zE:PfO!zE%l!zEQQ!zEPQ!zE9l!zE>V!zEQ!x7$R!x7$Q!x7+R!x7/!zU%R!x75S!w~+S!x73S!x7AU!x7F!tW$S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!yf>XQ22fV!yf6V!yf@T!yf:TfS!yf%m!yfQU!yfPU!yf9m!yf>Z!yfQafU!wz/W!wz$V!wz5W!wi+W!wz3W!wzAY!wzD!tK'X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!yE>\Q22fZ!yE6Z!yE@X!yE:XfW!yE%n!yEQY!yEPY!yE9n!yE>^!yEQ!wn$Z!wn$Y!wn5[!w]+[!wn3[!wnA]!wnB!t61!#Rv&df\!t63\!t6A^!t6>!x|>`Q22f^!x|6^!x|@\!x|:\f[!x|%o!x|Q]!x|P]!x|9o!x|>b!x|Q!wY-!#L>&df_!wY3_!wYAa!wY@!sh$`!sy3`!syAb!sy<!xR>dQ22fb!xR6b!xR@`!xR:`f_!xR%p!xRQa!xRPa!xR9p!xR>f!xRQdfb!wD3c!wDAe!wD>!sf$d!sfAf!sf:!x&>hQ22ff!x&6f!x&@d!x&:dfc!x&%q!x&Qe!x&Pe!x&9q!x&>j!x&Sf!w1Ai!w1:fV!#ahOifhQ1ufgO1Q1v!s,%w!s,%xfg!#ah%g00icS2rQ1ffi!u~-!#nr$g00l:S2sg00lYS2t!s8$m8S2uQ1CQ1ufhO1O2g00nPS2v!s:/O7!vL$!s~%g00ohS2w!t''^Q2s!s%$t!#oD$xQ!sw&v!sc%Q!sr&v!sr8114S2y!sr-!se+w!se1w!se-g012@S2z!t^'Y?S2{!sj%!v[&1SQ1x!sX$6!sV%3QS2|!sV$!sH$!sD'!#Xf$14`S2}!sA23!sA%6:S2~!wmMjfi!sg'<g017MS30!sK$!vk&!u~&!uF&!sQ'5!yt/!}:>mQ22fk!}:6k!}:@i!}::ifh!}:$31!}:Qj!}:Pj!}:8!tB'!}:8o!}:Q!yc$k!{W4!zT'!yh'u!tY%!yh'!s5&!zO/lQ!{>0!{1-k!{11k!s`6!{+:!s`0w!s`0z!s`&!zz7k!zz&Q!zu%l!zZ+k!zu&Q2}!s<2!vn%!zkNmfl!sb'<Q!zf-k!zf%!s,$!u$$!sL'!zf2!us'm!vU<l!vU1l!vU3m!vU<!s`0w!s`0z!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!~;HqQ22fo!~;6o!~;@m!~;:mfl!~;%2!~;Qn!~;Pn!~;92!~;>s!~;Vo!yx<n!yx1n!yx3p!yx<o!yx1o!yx3p!yx9o!yx1p!yb+o!yx-!s<1!yxTqf!sb+!yx0o!yx%!s,$!u$$!sL'5!}M7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<$v!s,%!u$$!sL'5!|iFuQ22fs!|i6s!|i@q!|i:qfp!|i%3!|iQr!|iPr!|i93!|i>w!|iVs!y<<r!y<1r!y<3t!y<9s!y<1t!x~+s!y<-!s<1!y<Tuft!sb'!y<0s!y<%!s,$w!s,%!sL%5!|,0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$w!s,%!sL%5!{IDyQ22fw!{I6w!{I@u!{I:uft!{I%4!{IQv!{IPv!{I94!{I>{!{IQ!xX$w!xX9v!xX1x!xB+w!xX-!s<1!xXTyfx!sb'!xX0w!xX%!s,$w!s,%!sL%5!ze-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$w!s,%!sL%5!z=B}Q22f{!z=6{!z=@y!z=:yfx!z=%5!z=Qz!z=Pz!z=95!z==p+01@!z@Q!x3${!wu+z!x3-|!s<+{!x3W}f|!sb'!x30{!x3%!s,$w!s,%!sL%5!yp+}f}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$w!s,%!sL%5!yU?p+01BQ22!v}$!y[5!s=,!y^;}!y^:}f|!y^%6!y^Q~!y^P~!y^96!y^AD!y^Q}!u|$!w|+~!w|V!w,$p+01AQ1!w:$@!x,2!s:&Q1v!s0+w!s0+!sX+5!y[&!tGQC!xS%!sm%A!tG6A!tG+A!tG+A!tG+AO1O5!yXAF!yX&D!yX9D!yX?!tk$!y[9p!vT+!ya%7!yaP!uq$!ydO!sW'!yg67!ygAH!ygQ!x,QE!va%!uG,!$9m$18]S38!sG$O1Q1R!sz&!s6+Q2cg01:2S39!t1@!t#&DO1O!st$!tB%!uf&!v2$Eg01;BS3:!s\'O2S3;Q!sK%!#eI/p+01G!#uC@!z81E!z8+E!z8+E!z8+E!z8EJ!z8&H!z89H!z8CF!z8=!v#&!z8$<!z8TG!z8SG!z89<!z8AL!z8M!sJ%f0Q!yL%G!yL2H!yL'Q!yGIG!yG'!{h%!yG/HQ!y5=J!#{RB!t`,I!t`RH!t`'J!sd%!t`-I!t`>K!#wI>!zm1I!zm+I!zm+I!zm+I!zmEN!zm&L!zm9L!zmCJ!zm=!uk&!zm$=!zmTK!zmSK!zm9=!zmAP!zmU!x~,K!x~RK!x~'!sd$L!x~/L!x~>N!#}IB!tNKL!tN'N!tS$!tN/M!tN>O!#yX<!zL1M!zL+M!zL+M!zL+M!zLER!zL&P!zL9P!zLCN!zL=!ui&!zL$>!zLTO!zLSO!zL9>!zLAT!#6;U!xlLN!xl'!vI$O!xl/P!xl>R!$#FAp+01Q!sf>S!$#F:!yR1Q!yR+Q!yR+Q!yR+Q!yREV!yR&T!yR9T!yRCR!yR=R!tQ%!yR$?!yRTS!yRSS!yR9?!yRAX!yRW!t>%!x+>V!x+IT!x++T!x++T!x++TO1O5g01;_g01<:S3@!t%$O1g01=YS3!t8%O1f>O3Q!sC/?4S3B!s8&WO1Q!sP%WO1f?O3!s4-!t]3W!t]+W!t]+W!t]+W!yc%!vz%C!#xa'p+01XO1O2Q1pQ1^!$_8,2S3C!wT,!sX+v!sX-!$_d6!#dl&!sM-z!sM2g01?OS3Dg01@cS3E!tp&XO1O1Q!s5%!sW&1S3F!t'0C!z%6X!z%'S3Gg01E@S3H!sA/S3IO2!sa6!t2'O2S3JO1S3KQ!s_%!tK,LO2S3!#9%%1SQ1TQ!sr$1SQ3KQ3G!y}/!}^A]!}^&[!}^9[!}^CY!}^=Y!u_%!uv$N!}^TZ!}^SZ!}^9N!}^A_!#NYO!za5!tD$Q!zO=[!zOI[!zO9Q3DQ!zE+[!zE%!z6E[!z6,OQ!z1+!s<$S3PO2Q!yP2P!yP,O!yP1!uH7\!uHI\!uHF\!uHK\!uH,Q!uH,!s<$S3R!uH5R!uH,Q!{pKa!{p&_!{p9_!{pC]!{p=]!t|%!u6$S!{pT^!{pS^!{p9S!{pAc!{p]v!tD+!y-E_!y-F_!y-K_!y-,T!y-,!s<$S3U!y-5U!y-,T!{N>!tw$`!twF`!twK`!tw,V!tw,!s<$S3W!tw5W!tw,V!z}Ie!z}&c!z}9c!z}Ca!z}=a!tz%!u4$X!z}Tb!z}Sb!z}9X!z}Ag!z}]w!tD+!x]Bc!x]Kc!x],Y!x],!s<$S3Z!x]5Z!x],Y!zT2!tN/d!tNKd!tN,[!tN,!s<$S3\!tN5\!tN,[!z'Gi!z'&g!z'9g!z'Ce!z'=e!tx%!u2$]!z'Tf!z'Sf!z'9]!z'Ak!z'S!x4/f!x4Kg!x4,^!x4,!s<$S3_!x45_!x4,^!yZ0!t/;h!t/,`!t/,!s<$S3a!t/5a!t/,`!y;Em!y;&k!y;9k!y;Ci!y;=i!tv%!u0$b!y;T!$Fd'S3c!y>K!$Fj9b!y>Ao!#4CVCQ3c!wT,!t{&!wQ3!sE'!%K]$!w]'!ub5k!{w-2!sf6l!sfBl!sf,!x\@21!x\&o!x\9o!x\Cm!x\=m!tW%!ww$d!x\Tn!~qS!$A09d!xY@23!xYQ!wL1n!wLBo!u:,g01FcS3eQ1!#KO/20!sg%C!$8K$p+022!uO-!$MN0f0!$MA'!x%$!t&$7i231z!tr$3ftQ3CfEO6!st,1!st<Q3C!su0!tX$O7Q!tr0v!t7+!tr03!$D,1!th,!sW$!w|%7!tc&q!#E4+fB!tj/2!$Ds2!sN+!st01!tg7w!t6+!tg04!$<'1!tg,!sW$3!tg0n!#>v+f?!tg/3!$<q2!sN+!st0!u]&g01G?!#xJB!%Od'ra!#xW-,2HHO<!zp$!~B%E!sD$!yj$!sN&]Q!%[4%~O1S3fO2S3gO2S3hO2S3i!sa-Tp,1SO2S3jQ1SQ2C!$6U$!%X;:!s+$2HO1S3kO1S3!#38$!s$-S3mO2S3nQ!t=%oO2S3p!t='VQ1T!yp+O2S3q!tB%!z+,3CO2S3r!sd&sO2S3t!t{/!xj+O2S3u!sd'w!sd0v!sd&wO2S3x!sd1y!sd,y!sd'!w{+!#\i$!#DC'2O2S3z!ss&{O2S3|!ss1f!ss,}!ss'!$az,2S3~!sd%40O2S41!sd1{!sd+42!sd'{!}'-!wC'2V!vx&43O1S44O2S45!s~&6O2S47!s~1!#5t&O2S48!t#'!#61'3MO2!sc$O2S49!s]+g01IdS4:!sb+Q1VQ2CQ!s8+!|P&3FO2S4;!sj-<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4C!#:'$3iQ4C!#9N@9!#9N$27!#9N7!s=&!#9N<25!#9N;25!~G$O2O1S4D!#9NR26!#9NQ!sW$!#9N4!tH'!#9N:;!#9NO!vo&RQ3pQ4B!vxA=!vx&;!vx9;!vxC9!vx=9p+028!vx%E!vxT:!vxS:!vx9E!vxA?!vxQ!vo%RQ3tQ4A!vxAA!vx&?!vx9?!vxC=!vx==p+02<!vx%F!vxT>!vxS>!vx9F!vxAC!vxQ!vo%RQ3xQ4@!vxAE!vx&C!vx9C!vxCA!vx=Ap+02@!vx%G!vxTB!vxSB!vx9G!vxAG!vxQ!vo%RQ3|Q4?!vxAI!vx&G!vx9G!vxCE!vx=Ep+02D!vx%H!vxTF!vxSF!vx9H!vxAK!vxQ!vo%RQ41Q4>!vxAM!vx&K!vx9K!vxCI!vx=!u0$H!vx%I!vxTJ!vxSJ!vx9I!vxAO!vxP!vo&RQ47Q4=!vxAQ!vx&O!vx9O!vxCM!vx=Mp+02L!vx%J!vxTN!vxSN!vx9J!vxAS!vxQ!vo%RQ49Q4<!vxAU!vx&S!vx9S!vxCQ!vx=Qp+02P!vx%K!vxTR!vxSR!vx9K!vxAW!vxQ9Q4<g01JoS4Lg01LES4M!#Oi%Up,1SQ3mg01MVS4Nfnp+01bg01NmS4O!uV3T!uV%S4PO1S4Q!#I8&EQ4P!s>%RQ4OQ3JO1S4S!sD&3KO2S4Tg01ORS4UQ1^Q3fO2S4V!#Mv%1^O2S4W!sU'f!#IB$1TQ3g!$,U&S4X!s/'Y!sN&!s\%Zg01P:S4[g01PVS4\!t,%f1O3pB0000i242Ha!v+$4S4]Q4ZQ4[!t9'!t-+!vb$4S4^Q!to%1bO2S4_Q!td+1b!td+1c!td,`!s/'a!t#&!tO%1b!tO,!tI'b!tI0!sk,!tI'cp,3HMB!xv$!#LO%Q:g01RQQ3:g01Si!#TJ&1K!%y?$4dO!#u$-!zq$eO2S4fQ1VQ4e!%yk&Y!#NK$gO2S4hO2S4i!|u$fQ4hQ3jf0!s1%f6g01USS4jg01Umg01V!w-+O2Q4WeS4kO1S4lQ4`f9Q!s3%mQ4Xp-0!y;$Wg01W4S4nO1g01W`S4oQ!s3&X@S4pQ1Cf!y;$qg01X^S4rQ1C!sE$Y<S4sg01Y`S4t!s;'ZKS4ug01ZjS4vQ4vg01[JS4wg01[jS4xQ!sQ&Q4uQ!sG$Q!sB$\NS4y!sB:]2S4z!%}T$]]S4{Q1CQ1TO2S4|g01^@S4}g01^gS4~!sA$3O2S50O4g01_JS51O7S52g01_jS53!t27f3O6S54O7S55Q2hQ4vO1Q52O8g01`N!sX,wO2S56g01a0f0f2Q4jQ2Sg01abS57O2S58Q1H!s9%bBf0f2O2Q57O3dg01bn!u,%f1O3O4S59i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zW$8i294__p!s4%9S5:!x<&!zE'f0O2S5;!x#$5<!s:&!s3$=!z~-8!s+$9S5>f0Q3op,1SfWO3i2:7__arith!tJ$:i2;7__sat22!s7$;i2<!s7&0!s7$<i2=2H!|C%=i2>1H!s1$>f1f0O2n20010!s#$12!s/&i2?1a!sb$?i2@!ss%19!s7$@!sy'A!t2&1!s7$A!tI'B5cstr!tG%Bi2C4cstr!s4$CQ4QQ4RQ4SQ4TQ4VQ4YQ4]Q!~~,KQ1;O1S5?O2S5@!#3-+5?!#3-+]Q1^!s7$S5A!#39'5B!s/'C!#39/5?!#3935D!#39/!sk,!#39%5EQ4_Q4aQ4bQ!#3E'!~;/1SQ3n!s^$!~C'Q!}t$Q4mQ5Bf<!}z%5F!}z/!}h$Q!}p&Q4qQ!}\&Q4s!{W7Q!}>9Q54Q!}<9Q!}7'cMS5GQ1CQ50Q!}@%3mO2O3S5HQ!}=$d0S5IQ1C!sD&1^O2S5JQ10Q1~O1O3S5KO4Q51O7O7S5L!|}+!tF?Q!t'$Q!s~%5JQ1<O3S5M!sn'8Q56Q5!yS%5!|K%!|B%!|:%!|2%!|/+f1!#]C$f0!u1$!#\O&5N!s=&1!s=%!w~2!|9&f0Q3j!|6$ZO3!|''D!zf&4!s7$D!zf%!{'%!{x%!{sC!{n%!{c/!{X1E!t/&!t@%E!t5-B!{^%O:!$_E$dSS5O!yW%g01dmS5PQ4MO1O2Q!s>$g01f8S5Q!s;$!#eg$!sT$m!#6N$5RO2!sQ'!si%gCS5S!si0Q2CQ!s9&!#au04O1S5!#?P$1S5UO2S5V!t1&!s~%O2Q4LQ!#@R'V!#cK-Q4Nfop+01_Q!#@M4!%_H%S5WO1Q!#@J'5W!tc$!~J6!|l@3}!|d54XQ5:Q5>f0Q40!te+fH!xQ'!x@s!x%/g01hQ!#kM%3HWF!#vO+!&7b&!%x6'!#4Q$!&BQ+!#kB'9O1S5XO2S5Y!w,%!va4V!va'Z!va0Z!va:5@Q5CQ5DQ5E!#69%5XO2!#6-,X!#6-'5Y!#5{+[!s/%!#5x0X!#5x2!#5u0Y!#5u0!#5rE~!#5r:[Q5FQ5Bf?Q4kO1!#5u+!#5x4g01ifS5\Q1CQ!#@p$!~a$]f1g01jDS5^Q1CO1O4S5_!#6IZ!#?P84O6S5`!#5DA!#6_%g01jbS5a!tt$!#@i$!&M:%2S5b!#6_&rO2S5cO3O3S5dQ4}Q!#6_,!#6\I!s]%!#6NJi2F4__x!#Kr$F!#6\0CQ1Rf2!#6_'1pf1!tp$!#6f'!#6c'1pf2!sA'!#6j7F!#6p+}!{\-!}T+OO!#6n$:i2G!#5v%!tu%G!s+$!#7,/i2H2H!#Ac$!#@$$=!}q`!#7$%i2I!tG&!vD%I!tM-!~<&!s+$>O:Q1R!#6U&~Q!#7;1Q!#76%!#rG,!|'$s!#7;%e!#7;-~Q!#7625V!s_/!sT%O2g01kES5f!tG-n!#7V&!&J77!#w,1LO1S5g!#7t&!$1J$!s$2S5i!tS+!#wo;!#wx0!sx'!su9j!#8}/!u,-l!#9s-1lQ!#9T$k!#9T1S5lf!$$Z$lXS5mQ5lO1Q!ux0~Q!u%-5j!vV5!sO,!tB-5k!w#7S5nf!s6$mQ5!#3X$mm!#|UdSQ1T!sN'O2S5oQ1S!s6'Q4dO2S5pO2p+02H!%ZnNp+02[p+02Z!$&,%YO!$XL%!s0%w!s0+x!s0&!&=j$!$#Z'[!$'/<!$+^-!#9F$!$'>-!$R_$7!ss3!%H,8!si4v!si>!%?,8!si4w!si3z!si,!%7M5!sT'!%7P+!sR$!sI$!sE-!%0b%!sB8!#[J$!${vO2\!t`%!sk,!%$}12Z!ww+Z!ww+Z!ww+ZO!%ZtKp+02_!#_o%]!#_o8]!#_oB[!#_o<!y|%O2O1S5q!#_oS!$SY'!#_oJ\!sQ6MQ5q!#_o@a!#_oO!z3+]!{kI\!{k4\!{$6^!{k?]!{k4]!si9!{k=]!{k4]!{k6^!{k<]!{k4^!{O/]!{k1!sB4!{kW_!t`%!sk,!{k3]!{k+]!{k+]!{k+]O!%[y:!t'$!w6?^!w64^!w66_!w6?^!w64^!w66_!w6<^!w64_!vr/^!w61!sB4!w6W`!t`%!sk,!w63^!w6+^!w6+^!w6+^O!%\ZIp+02c!#3y%a!#3y8a!#3yB_!#3y<!yM%!#3y$r!#3yS`!#3yR`!#3y8r!#3y@e!#3yXa!zt?`!zt4`!zt6b!zt?a!zt4a!zt6b!zt<a!zt4b!zX/a!zt1!sB4!ztWc!t`%!sk,!zt3a!zt+a!zt+a!zt+aO!%]V8!t%$!vI?b!vI4b!vI6c!vI<b!vI4c!v,/b!vI1!sB4!vIW!zn$c!sk-!vI3b!vI+b!vI+b!vI+bO!%^-Gp+02g!~=&e!~=9e!~=Cc!~==!x^%!~=%s!~=Td!~=Sd!~=9s!~=Ai!~=Ye!z/?d!z/4d!z/6f!z/<e!z/4f!yk/e!z/1!sB4!z/Wg!t`%!sk,!z/3e!z/+e!z/+e!z/+eO!%^y6!t#$!u\<f!u\4g!u@/f!u\1!sB4!u\Wh!t`%!sk,!u\3f!u\+f!u\+f!u\+fO!%_HEp+02k!|c&i!|c9i!|cCg!|c=!wo%!|c%t!|cTh!|cSh!|c9t!|cAm!|cQ!yB'i!yB<h!yB4j!x~/i!yB1!sB4!yBWk!sp$!sk-!yB3i!yB+i!yB+i!yB+iO!%`24!s}%!tj-j!u-1!sB4!u-Wl!sp$!sk-!u-3j!u-+j!u-+j!u-+jO!%`SCp+02o!{H&m!{H9m!{HCk!{H=!w?%!{H%u!{HTl!{HSl!{H9u!{H@31!{HQ!xl'm!xP/l!xl1n!sB/m!xlZo!sp$!sk-!xl3m!xl+m!xl+m!xl+mO!%a4/!sx%!te-n!teY30!sp$!sk-!te3n!te+n!te+n!te+nO!%aOD33!zQ%31!zQ8!s=&!zQ>o!zQ=!vt%!zQ%v!zQS30!zQR!sW$!zQ6v!zQA5!zQQ}!v3$!xK-!tE$!xKW3p+032!sk&1!xK531!xK'!s0%w!s0+!sX+!%aaW34!xe%!sm%2!tG62!tG+2!tG+2!tG+2!%DfC37!yj&5!yj95!yjB33!yj<!vT&!yj%w!yjT4!yjS4!yj9w!yjA9!yjQ!x,Q6!va%!uG,<Q1R!%[6$36O!%[6/!s6&!%L>K35!%L>%3!wn$!%k$&!v$$6!%FP<38!%aEM!tb%v!s0+w!s0+x!s0&!ytC;!yt&9!yt99!ytC7!yt=!um&!yt$x!ytT8!ytS8!yt9x!ytA=!ytM!sJ%!%aE&38!y529!y5R8!y5':!sd%!y5-9!y5>;!%aEK3:!t`R9!t`';!sd%!t`-:!t`><!%aEK!t`%v!s0+w!s0+x!s0&!zmC?!zm&=!zm9=!zmC;!zm=!uk&!zm$y!zmT<!zmS<!zm9y!zmAA!zmU!x~,<!x~R<!x~'>!vz$!x~/=!x~>?!%aEi3=!tN'!wf$>!tN/>!tN>@!%aEI3>!zL+>!zL+>!zL+>!zLEC!zL&A!zL9A!zLC?!zL=!ui&!zL$z!zLT@!zLS!'>08!tH'!zL;E!#6;U!xlL?!xl'!xC%!xl/A!xl>C!%aED3B!sf>D!%\?G3B!yR+B!yR+B!yR+B!yREG!yR&E!yR9E!yRCC!yR=C!tQ%!yR${!yRTD!yRS!'>F8!tH'!yR;I!yRW!t>%!x+>G!x+I!%|4'3!%|4'3!%|4'3EO!%aE$oCS5|!#D}B!$0e=Q2xg020XS5}g021CS5~Q2x!&az&!s%/xO1S60O1S61O1S62O1S63O1S64O1S6!'c7$!$BN&8O1S66O2S67g021[S68g022@S69Q1CQ5~Q2EQ1Vg022_S6:Q2xQ1^Q4jQ1!$M#%6;Q65Q66!s:&!sr%<O<!$C@43!$nh%S6=O!$C@,6=O1!$F{U67!$F{7!$PN2!$A5%!$A0+!$>|?Jg023AS6>!$?x%!uD%?!$?4%!$?2:!tZ$!s1$!$H,~CO4O>Q2d!yS%g023hS6@!wN$Cg024ES6Ag024aS6B!s<%O2S6C!yM%5AQ1E!z/%2sp!z41O6S6Dg026SS6E!s`%Q1TQ1TO4S6FO4S6GO3g0273S6H!sF&6GO3!|A%1RQ1S!}{+g027PS6IQ1<f0O2S6J!z+%6JQ3rO2O2S6Kf4f1f2!v0%S6LO2i2J2Hx!vG$J!s+$2Q1=Q6K!}B0!&$G1!sQ$!}B$!|ca60Q5}Q5~Q60Q!|%+!$c<$!'iV$6M!xt&NQ68Q!{|1Q6:!s^$M!{c'MO2!{t&!{i:!'H,%S6O!{i0O!{iYN!{iu!{^&!u?$>Q!{aFN!{a~!{a9Q!{\'Q6AQ6C!wH$DQ!zh%PO3Q!zc,P!zc2!$$N&!zT/v!zT%Qf6f1Q6L!#8v%!zF/Q!zF0L!zFz1!zF'1!zF,r!z9&R!z9:1Q1r!#72&r!z9C!$zl%S6S!z90S!z9YR!#6|uc!z1JR!z1~!z1J1!z1,T!z10T!z12y!z16z!z1%Uf8!z1;U!z10N!z1z3!z1'3!#5Q/gO1S6V!z9&W!z9:3Q6V!#5L&V!z9CL!z9'X!z90X!z9YW!#5L{VO2S6Y!zDJW!zD~!zDJ3!zD,Z!zD0Z!zD2{!zD545!zD%[f:!zD;[!zD0P!zD:g028:Q1E!zC/!#?J3p,2HLO8!st$Cg029PS6!':}$!y}%]Q1TO3g02:0!sqLV!%M`'g02;F!s^P!%J&,g02<_!u6PQ6\!vq-!u6$^!u6'>8!tVRf!tV-?O!scR!#N7&!sd$@d!u<U!$1i+O2S6_!u<'B;!sqUw!sq0`!sq'CR!sqK5O!uM&!%M&/!t-$4;!su$!u]$Dg!tjLSQ1!$Jw+!sc$F=!scRw!sc-GS!scK3qp+03V!+#>;p+03]O!&0d'=!#Q|%^!'xX%6!+$4%6aO2Q1P!{K$!#Rp/!sU11^!sU&b!sU$Q!&OP&44O2S6cO1S6d!sd>KQ11Q2;O1S6eO1S6f!st&g!st%!%WF6!$^I,!%W656!%g`$6i!tCA2!%W|$6jO1S6k!tC&l!tC&S!#3-$HhS6m!$[|'1rO2!$mc+Tn!#6W&20000S6nO1S6o!tC@3kO1S6p!t;&q!t;$g02IE!s}$:O1S6rg02JSQ!&2F06sO1S6t!t&@5TO1S6u!t&&v!u?%4!vq$w!s_@25O1S6x!s_&y!ux-Q!us/TO2Q1T!uv'!us3zO1S6{!w8AiO1S6|!t6&}!t6%1!+9U1!s%5~!xO3O1S6!s;$S70O1S7!zY$!yp<!%oV%72!tF%73!tF,2Q!sn'4O1S75!'}>&!s$'!#^2@`!#^2%^!#^28^!#^2B\!#^2<\p+03!'L5$7!&d/P!~8%1O!#^2O!'L;87!&d5@3!'L>P!wg/`Q!#3`AaQ6bO2Q!#3=6aQ!~w$!~;7aQ!}u$!}97aQ!|{$!|P7aQ!|:$!|27aQ!{t$!{=7aQ!{#$!z:4aQ!yw$!yb7!sg1b!uY=b!uY=b!uY=b!uY=b!uY=b!uY=b!uY:b!uY9!|;Ad!|;&b!|;9b!|;C`!|;=`p+03!'Ov$7!&faS3a!|;S!'O|87!&fa@3f!|;\d!y?=e!y?=e!y?=e!y?=e!y?=e!y?=e!y?:e!y?;!se1f!u<=f!u<=f!u<=f!u<=f!u<=f!u<:f!u<7!{SAh!{S&f!{S9f!{SCd!{S=!zA$!'SG$78!sK0!{SGe!{SS!'SM8!tH'!{S;j!{S\h!xz=i!xz=i!xz=i!xz=i!xz=i!xz:i!xz9!sc1j!tw=j!tw=j!tw=j!tw=j!tw:j!tw5!zqAl!zq&j!zq9j!zqCh!zq=hp+03g!zq%9O!zqSi!zqSi!zq9!$3Y&!zq:n!zq\l!x]=m!x]=m!x]=m!x]=m!x]:m!x]7!sa1n!tZ=n!tZ=n!tZ=n!tZ:n!tZ3!z7@40!z7&n!z79n!z7Cl!z7=lp+03k!z7%:!z7Tm!z7Sm!z79:!z7@42!z7[40!x@<41!x@<41!x@<41!x@941!x@5!s_12!t==2!t==2!t=:2!t=1!yUA4!yU%42!yU8!s=&!yU=40!yU<40p+03o!yU%;!yUS41!yUR41!yU9;!yUA6!yU\4!w{=5!w{=5!w{:5!w{3!s]16!sx=6!sx:6!sx/!xsA8!xs&6!xs96!xsC4!xs=4p+043!xs%!''LS45!xsS5!xs9!''L@4:!xs\8!w^=9!w^:9!w^1!s[1:!s[::!s[,!x9A<!x9&:!x99:!x9C8!x9=8p+047!x9%!'$pS49!x9S9!x99!'$p@4>!x9\<!wA:=!wA,g02L!#fs$SQ1TQ6zO2S7>Q1VQ6z!#jV$7?O2S7@g02MW!sO-nO2S7A!sO$n!sO&BO2S7Cg02Rl!u-$p!#xL&+04=p+03_O5g02PPS7D!$eB$4>!#fJ'TO2S7EQ65!#on+5!&BU%7E!s+$!sZ'@f0!sM1!ut$3f0p,1Sg02T=S7F!#\5%6!s],?!t6$!s_0g04LS!sy$!ty/?p+03aO5!t@-!tt'5UO2S7G!sl$K!sl-M!sM$A!sl/@p+03b!sl/A!#i-,5hO1S7HO2S7IQ65!y6&@!su&O>!sY&B!$p{:4AO1p+03:O7!t/,B!z1$!#rd'uO2S7J!tz$!{-AA!{--5g04PP!#m5%!%X@3XO1S7K!%p--!s@$!&Ga'1KQ!&oE$S7LO2g04Qe!tg$!t4%2g04RGS7MQ1V!s=/Q1!wK$A!s:$O2g03@[S7N!sI/O3Q!s7%C!sK&Q2SQ!so+D!s@$!so+!sJ$D!#8pBK!#3]%I!#3]8I!#3]B!+WM8SQ1Cf!s~$Gp+04F!#j20O1S7O!#3nS!+Wg,S7P!#3qH!+Wm8!tK'!#3q:!+WpN1!wC&E!w4&g02YJS7Qg02YkS7Rg02[9S7S!z[&Hg02\ES7Tp+04Jg02]OS7U!u^$UQ1!|#%!s0$Q6c!s9'!#m}%!s=&s!s/&4e!s8'z!s/'n!sX&+04F!s1,E!sE&!{y+!s5&K!s50!vN%G!sE,!wSA!'A|%S7VO1S7WO2S7XQ2WQ1CO!+o33!s$,g02]lS7Y!s0$_9S7!%OQ%!tF$1w!s0&g02`KS7[!s5,b1S7\!tE'4g02cWS7]O4S7^O3S7_g02g=S7`Q2Yg02mES7ag02eoS7b!$Gm6!s%p65O1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84g02kYS85Q1TO1O4S86Q2UQ7RQ7`Q57g02hKS87Q7bQ!s\%8Q84O4S89!sM%g02daS8:Q7bQ!tH$8;Q1TQ65Q!w%%!t4%<O1S8=O4S8>!t+,2YQ7aQ8=Q!tK-?!sE/g04Rkg02i=Q6MQ8=O2S8@!sT/A!sT&8:Q8;Q5U!tE-!t@$BO1S8CO4S8D!sP07H!sP-!sK$EO1S8FO4S8G!to2g02oES8H!tF'Q8CO2S8IQ8Hg02jKS8JQ8F!s<&K!sL$K!$Dx&8LO2S8MO4S8N!s}5n7S8OQ8OQ8HQ8K!sh$!s1$F!uY+2S8PO2Q!sm%Q!up/R!uF-=Q6u!uF-!uA$SO1S8TO4S8UQ2WQ7RO1O3S8VO3S8WO3S8XO3S8YO3S8ZO3S8[O3S8\O3S8]O3S8^Q4OQ!}y$8_!#@`%!~&$8`!$7c$g02V3S8a!$+r18bQ3uQ4Z!#A;&`O!%dH+000S8cQ8a!$0W18dQ!&TI$1T!s7&e!s4'^!se3fQ8ap!$3I'8gQ3jQ!sU,]!sU3h!$9Z:!tT$!$/o/8iQ3y!u0-_!sr3j!$:65!$6&%Cp+04Q!$-m$1!&-Y'7!%{0$8kQ4`f:!s3&l!%{=u!$;,@|Q6>Q50!$:z%S8mQ54O7S8n!%j|&g03A8S8o!t&U50g034[S8pQ4|!%kE&6S8q!%zrQ!$2b$f0O2S8rf!{\$s!vw%f1!$3Z%3A\S8t!wR'u!#<o,!%zy+!#<]$W!&4U$+04W!w]$O!%{/'K!%ie$3!&+4$Ki2L!s7&!$=3$Li2M2H!#=V$M!s+$H!$=eBi2N!%ja%8!s7$Ni2O!s7&!ur%O!t$'P!t9&!&+;$P!tP'Q!s=&!tr%Qi2R!s7&!%m3$Ri2S!s7&!vd%S!s+$!$>g%!z=+g03=TS8vQ7^Q84O2S8wQ!s4&!#3N+xO3O1eQ!#?V+!sF$6O4eS8yQ7QQ7RQ7_Q89Q8]!vk$!si'8O2S8zQ8wO2!se49O4e!sb->Q8\g034=S8{!#@B&1CQ1{Q4o!+nb$8|Q8|!#BQ&?Q8|O1S8}g03<NS8~!t&&JQ1!$?`$65O4g03>^S90Q8|!y8$9!#Nk&Cg03?@S92f0O1!#K{+3O2i2T2bs!x1$T!#Bo%3g032mS93!u5'!#L[2!s/+f8Q!u3$!s@,1C!t>%!sI,0O3!s|%Q8_Q!#5i&Q8bQ8cQ8dQ8fQ8gQ!#4+>iQ!#3V7!t51!uJ-!$F}'8kQ4`Q8lQ4X!#3JB!}pAQ8p!~t,!}dAS94!uz+f0!us%1!s>$5f0!ts,!{A%!$GA$K!{^%!|ZO!s+$N!s+$!|D&!s+$P!sv-Q!s+$R!s+$!{p1!$B|-!&#?%pQ66Q2E!#Bd$96O2S97O2S98O2g035BS99!sZ,98Q5}!wN$!&ei$!s>,O2S9:!#OJ$!sB2!t6/6!t-$;O2S9<O2S9=O2S9>g035eS9?Q42Q9:!s+$=g036NS9@Q42!s%$jp-0Q42O2O3Q68Q!$_q%V!w1$!vW$!$Nb$!$a$$374Q1V!vh%O1i2U1y!sJ$U!sP%S9A!yS5!$Np%!wm+2Q98Q9<g037RS9!$am%!s%1]!tL0!s19]!sS&!t+$g0388S9C!tv+8[S9DQ1]!ty&4O2i2V1m!sc$Vi2W1n!s1$W!v`$^Q6;Q97Q9;Q!t^9p!t^Fp!t^/Q!tY'Q9DQ1p!tT,!tO%!tJ&!w~$Q6<Q96Q66g039?!$RU%!s%%2EQ2E!t>:69!vv'Ef0O1!t$&!$Rr-OBOBS9EO<O6!#3+^!&-?%!yr%F!&-B+9;O!&-B&9<!#@:&S9G!s/'H!&-E/9;!&=?39I!&-H/!sk,!~;$4S9J!#4O59>!$T7-9GQ8lQ4`f=!#@l$9K!#4EE!&,]P2!&,BH!$T|%44O2S9LO3!&+w/S9M!&+z-!t8Z0Q6>!&,<,7S9N!#@uB!y^$RQ5;Q!&,$&44!&+y%S9O!#3[$5=!~0$Q5AO2O2S9P!#@i-!#6],p+02>O!#@I$:!#5^,K!#60&!#6h|i2X!#?k%!uT%Xi2Y!s7&7!s7$Y!s+$!$We+3O6O8Q7EQ!#bE,1{Q!#>:-8}Q!#>,'I!#Z@%8vQ!#XL$KQ!#XGvGQ!#XR2!#6',!#XG<H!s6+7P!#WnDQ7YO3Q!#Wd'H!#Wd'HO1Q!#W_$!s0$\!s0&O4Q7]O4S9QQ8!~A$RQ1TO2!#A2%Q!#@{+Q!#@v%8vQ9Q!#Ri$9SO3!#4#%T!#Bz5>!#Bz0?Q8[!#@=q!#EV&!#;Z,!#Lq/!#@<N!~u98m!}n+!#JtDQ1CQ8rQ!#J<0!|Q-fx!|N0!#@2~!#@26!vL+!#G~%=O2Q!#Hd9?!x%1AQ8Zfe!sd1@!sd&!sb4A!sb1DQ8YQ!#Fu+Q!#kc0!s/+f7!#Ft&!#dU'!#Ft'!sI'!#Ft~C!ta5!#Ft994Q!#EN$!sM'!#EN~!#ENF!u-'98O2Q99!s7/!#E'%!#<P$!u#+2S9TQ1V!s`1S9U!#8_$!sB3<O2S9VO2S9WQ9?Q9TQ9U!s+$VQ9@!s/$T!#Dt%9T!#DtA9A!w+5!#@U&!tk+!#DM$Q!#@He9FQ9HQ9IQ!#?18W!#?16Q9K!#Xp$!s%/Q!#DB42UQ4ng039dS9Xg03:PS9Y!#ER$J9S9Z!s1&b!sU$^O2S9[g03;9S9\Q1CQ64O2S9]O3Q!s\$Q!s<%2xO2S9^!s4'tO2S9_O3S9`O3g03;bS9aO2!#4u&O3!$n7+!sW$!s+0!$nI$f6Q!&H5-!tD$bf6!sE'O4O4S9cf6Q5]O4f1!siF5O2S9d!si3e!sL+!sR/3O2S9f!sR/S9g!sv26O2S9h!sv1O4S9iO4S9j!#]$w{Q1CQ7KO2Q4}!&IP&gO2S9k!#QE'!&J\88O6S9lO7S9!#8e+!#^ip!t_+3kO2!#Dm'n!t_;9O6S9oO7S9p!t_~!t_$6e!t_-q!t_;:O6S9rO7S9s!t_~!t_$2<!t_-t!t_;;O6S9uO7S9v!t_Z8m!#IyI!&P8$5JQ9kO3!#Iy3w!#Iy-!v0y5g!v0-x!v0;<O6S9y!t\-9NO8!s$,!#dgEFi2Z4__x!#<|$Zi2[4__x4!s4$[i2\4__x!$'z$\i2]4__x6!s4$]!s+$9i2^4__p!#Dg$^i2_4__p!sr%_i2`4__p!sr%`i2a4__p!sr%a!#7;D!#;1$7Kf1O2!#3_$z!#;E'!s6%{f8O2S9|Q1RQ9{f:O2S9}!s3&<O2S9~Q!#g5'4O!&S5&4!'C{$f!%k[$3gO2S:0!$&V+Tf7O2S:1f?!#<0%{Q1Vf6!#Mi%!#l4-!s+>!&S~0Z!s+$[!s+$\!s+$]!#h5$!s+$^!s+$_!s+$`!s+$af0Q3oQ3wQ3{Q46Q7L!#Jz,!#m~&!#p9&!#dE$!'L}+!#B>&Ip+02>p+02Fp+02Jp+02Np+02RO!$~e$!#O^~!#O^5!s+$X!s+$!#OH8!#O:E9RQ5U!#L>ECO2!#L;?D!#FT0GQ8X!#FT/!$2C,G!$'j'GO1f6!#FV%!sB-!#FW&!#OF'!#FX~!t6+S!te+S!#FZC!sN%Y!#F[~!#F[H!vT,!#F\&!s8/!#F]/!s?+O2S:!#]1$!sc0S:!$@J%!sC4<O2S:4O2Q9?Q:2Q:3!s+$4Q9@!s/$!#dS&:2!#F]D!xp6!%;3&!tm,!#F`~!#F`-!v92U!$7u$V!s5,!uq$!&fJ0!#G-0Q!#_2~!#_23!#]x$!&sl'0Q!'t/$!#:q&:5!#:S1!#^;KVf0Q1cO2S:6O2Q!#]y3!v-%\O1!|'%!#]z~!#]z;!s+$!#5Bd7H!#5BEF!#5BAG!#5B0NQ8WQ8{Q2SQ57Q2S!#Ym,S!{h$!%%U<:7!%#:%7NQ2!#]g/!#QB+:8!$--'2S:9!ss<O3O1i2b1b!u-$b!t`&2Y!t`0!sc':7!%8A$!sP%!#\cx!tw,O3S::O1S:;!#6T7!%=}B!$%1V!&n<%!vW,<Q!$%<0!%>C;::Q!$$W&!%>L/!#8+~!#8+5S:=Q:;e!y00G!y02>!uW/?Q3BQ1HQ2SQ:?Q2YO3Q1!&wM+:8!#BH&!s<0>O2!sZ'9!sZ$!sJ%g03B9S:@Q!t1/!#<jr!tU,2!#<r-!uW/!&vG-!yH-!#V}IQ9X!#V=/63O2S:B!#VQ0!,BJ%2Q9_O3S:CO3Q!#VCE9cf2!#T@+f1Q9iO4!#8FC!$1~Eb!#Si&!#LzX9nQ9l!sd]qQ9oO7S:D!sg[tQ9r!tM]xQ9uO7S:E!sgZ52Q!#Nx/!w7@:<Q4}!#QT,bO3S:F!~~'!#OXQ!s+$Z!s+$[!s+$\!s+$!#O8%!s+$^!s+$_!s+$`!s+$!#NpFV!':x&:G!#NE%7!#M[&f9!s0+;!s0+=!#N5%U!#N'$!|r/f6!#NF$H!#N2~!#N21!#B+'YO!-Kj$S:I!#NG/!#NDA!#d4'!sl+fop+02;p+02Cp+02Gp+02Op+04P!#ND/!#7U~!#7U5O4O6!#;A4!#=s$:?!#>@=J!#mw%N!#hQ1:K!#7v,KQ57O3S:LQ3q!#7l%3qQ:L!#7T+Y!se1!#7Rq3q!#7,9Q!#s<X!$@&'Q8m!$?2O8sQ:G!z^49f0Q3s!uu+p+02KO!'53-!x{~!x{E!xs&K!xs<Q!xs%S:MeQ:Me!#t73IO2!s1'MO2!#t?7N!#Ei0RQ8V!#D/7g03@=S:NQ:NQ!#ES-!#EP+1TO2S:O!#E=<2!#>P,!#yE$!vo$!#EG9!t9%1TQ:7!s`=:=!sW6!%GB$!sW2e!t{,G!t{+P!|8-P!#A0+T!uL,!#A2':!#@}'O!#@},Q:@!s{2!#@zuT!#@r+!#@d8!'=;':I!#5E+!#5/$!{2~!{2Q!wd+!{;&P!#50=Q!x-;:>!#5?/R!x,-R!x,+!#8H'!#F80!s=,!#F9+7NQ:8!#5S-!xH1!t=0!xGu!t`,!#F+<!#=d%!#LW3_!$Oxy4}!#Dx+S:SQ5`!';sK0!#AL,bQ50O3S:T!#AL'!#ABK!';y/Q5=f2O2Q1Sf1Q2C!-Q>$O!';Z>!{i/!#7~-4P!';]&!zz-!{r~!{rE!{o&R!#8+=!{o7S:UeQ:U!#8;4Q!$,L<R!#830!$[>'!#e?/JQ65Q7XQ7Xf5!#e1%7X!wM$!t4$7P!$+U~1!$gdC!+ly,S:VQ:V!$Lj<!|?B!#IR?FQ8pQ!#ID'!ztG!zk'!u;&f0!#HD$WQ:W!$L~&!zb%f0!uM6!-%,'S:X!%fA-!t6$!#gD~!#gD?7X!#g='!s1$!#g6/7XO2S:YQ1V!sN'S:Z!#J\$!s<,<O2S:[!#fy%YQ:Z!s+$[Q9@!s/$Y!#fy&Y!#fyD!zR$!#fk%7X!#fd~!#fd9!zXB!-4W,S:\O!u,$:\!#g%C!#O&E!s%'!#W;2]!s/'^Q:CO3!#Vx%S:]!#We87cO2!#Wv05!#W]%!#WZ3!$-y@!#Wh$bf9!$,9%9O2O4f9!#Wv,2!$-a19!$,i/8O2!sT/O4!$/A4!t1%d!s{0!sk17!sk3!sF+!sc&h!sc29f!$-y%:^!#;|B:S!#V?B8!$,wZ9u!$$|J!s/$!$/d%9O2!s1'1!-}f$2O3S:_!$%<1O7S:`!$%<~!tj$T!$%<+:aQ9yO7S:b!tD~!tD$6j!tD-c!$&Z:=O6S:dO7S:e!#]Y\!t&:>O6O7S:f!#]3\!t#:?!t#%g!t#D!vJK1`O2S:h!vM+i!t$`!#CR':hO3Q8pQ:_!t$+j!t$,!xN\!#<T'S:k!#=+C!$Si0!#_L-!#_Rdi2c4__x!sR%ci2d4__x!sZ%di2e4__x!#_p$e!s+$!#_|^!s%'5=Q:GQ1Rf!$UX&2Q2Cf5f6!$//'O!$/+,;O2S:l!#`1&:l!$/6&:lfA!s0+!%1<$Q1Tf9O2S:m!#?x+9f:O2S:nQ2Cf;f<O!,t9&SQ1TQ:n!#:P%n!$/}P!#a'Zc!s+$d!s+$e!#I,$!s+$!$0ID48!#a'B3LQ!,&]'!#yo$O1S:o!#=J5!+zB+:p!#=s+fD!&}U$:!$0~5Rp+02^p+02bO!']a$!#zgP1!#zg~!#zgKSQ6u!#zgET!#zgAUO4eg03C]!#Jq$O2O6!s$1S:qO6O6g03D>S:r!sc/!%$+%6Q8^O3O4S:seQ:sg03EKS:t!sw$!t;'IQ9QO3S:u!s['U!s/'!%$s'!%%s&!%&{'!%'V+!%+1'!%+h&!%,8'!%,x&Q86!%%9,:v!$ZT4S:wf0O4Q!u9+IQ9QQ:wO4S:xeQ:xg03F_S:y!ve$!%Cl&LQ6aO2S:z!%vT<4LQ6bO2S:{Q6dO3S:|!sG6gO2S:}Q6iO3S:~!sG6lO2S;0Q6oO3S;1!sG6qO2S;!%W=$S;!tR7vO2S;4Q6wO3S;5!sG6yO2S;6Q6{O3S;7!sG6}O2S;8Q71O3S;9!sG573O2S;:Q75O3S;;!sG529O2S;<!%=s%H!wR$;=!sN5!&#-%QQ1NO!sz$>!%>N-S;?Q4[O2S;@O2S;AO2S;BO2S;CO2S;DO2S;EO2S;FO2S;GO2S;HO2f[Q:yQ:|Q;HfW!s1$~Q;GfSQ:yQ;1Q;FfO!s1$3Q;EfK!s1$5Q;DfG!s1$7Q;CfC!s1$9Q;Bf?!s1$;Q;Af>!s1$=Q;@p+04D!s4$?Q4[p+04CQ1N!#Eh$!s$3!uj,!yQ$!$c~+L!$c~wHQ!$d12!$c~GIO!%=GII!#M/+!$dNS!,SZ'!s0$!$dN$I!$dN'I!$dN+;IQ8;!%BO2:{!v]&;IQ7bQ7{O1S;J!sL4}!sL,8JQ8;Q85Q6hO1O2S;K!sT3;0!sz081O1S;L!sL42!tH1}O1S;M!sL44!sL1~O1S;N!sL46!t@10O1S;O!sL48!u<-5Q7!sL$P!sL4:!sL14O1S;Q!sL4<!sL-8!sD4>!sD-4!sD&4[!%E~2!s$%S;ReQ;Reg03G:Q;!~J'UQ6B!#me$HHS;SO2S;TQ!&[p$;SQ66Q8;O4Q2UQ!s=/1^Q;J!s=56fQ;K!s=6kQ;L!s=6pQ;M!s=6uQ;N!s=6xQ;O!s=6|Q;P!s=572Q;Q!u-6MQ88!s=6QQ84O4Q2WQ;T!{z;S;UO3S;VeS;WQ;VQ:yQ1RQ3jQ1Vp!&<13!s%~!s%L!,?o$!s$<S;X!sGA!s$CS;YO1S;ZO1S;[O2S;\!#GI%!%Xg'cO2S;]Q1VQ6cQ!sJ%^O2S;_!sM&5o!v[$!#6%%6VO2S;`O2S;aQ1R!#[A%7@!s+$C!t$/!#3x$2S;b!%8X%IQ1\O2S;!t?$d!sQ3HO2S;e!sQ&HQ1KQ;XO1S;fO2S;gO2S;!#\J$!%+f3!u%%iO2S;j!sH&!$fr1!sH%kO2S;l!ur0!#7@$J!#4i$m!$%t+JO1Q!tG%nO2S;o!s[0!#7eA!&[&&;pO1S;qO2S;rO2S;sQ1VQ;r!z@$1Q;!+Gv$;tO2S;uO2S;v!#<v%wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2Q:yQ3jQ;\Q4OQ!tC$<!%CD&!tL$<3!$#}lj!#vF?!+C9$!$Sg$!#v@~!#v@AQ<2Q!ukn;\!$&jo!+?JK0Q!&oi'!z~$<4!#UN&<5!$'JO5N!%%H$!sl%6!$'T8j!x%[1!#rOpQ:yQ;_Q<1!s/$]Q;^!x=s]!x=p!#ZfW!$Fj'2Q12Q43!#7P%<7!$l1$!%>E,4!#y>J4|Q4}g03IV!yS&9LO3S<8!#y@N!%Iw-SQ<7f0O2f1!#Xn&Q3:f1!%20$<9!#yC5!y]$!&Sa'2V!~a~!~a~!~a9^!yJ~!yJ+!+L\A!#~i&!+<=R<8Q6>Q!#3D'!+KeVf0!#_B'VQ<9Q;[!xn:!yM$!xq$O2!xx\!#3XvaQ<0Q:yQ5oQ;`!y4r5o!#;\?5p!&\e'+024!{}~!{}~!{}9`!{}~!{}R!%?V%d!#o\'!$0OM6>Q6Y!|,a!tG$2!#<V$6V!|+:5o!xx~!xxQ!{}%4iQ;~!s/$!x3$!y4q4f!$UaBQ!#lL1!$,T3!#|99!#{l&5Q9dO4f5!#zU,5!sI4!#|l'5!#|0@!sW3f!sW1!t$,!s+%]!tE3!%'t/<:!#D5C2!#unY:a!#un:7O6O7S<;!t#[cQ9lO7S<<!sgC!$Vm\xQ9rO7S<=!sg+52!#t;g!#sc6!z$>5!#d~$Uf6O2S<!%|]$Uf8O2S<!/\'$Uf:O2S<@!s3&<O2S<AQ1U!#r+c!#ql5!#qf1!#qcA4ef4!#pv6O>!vK$!#9N~!#9N~!#9N-4h!#3@b!}6E!#N:K4!%,[,<B!{_C!}4E!|mg!|N-<B!|N~!|N<1Vf0!v8$Q<>Q<?Q<@Q<AQ1Vf5!s<$!|4~!|4M3!|4~!|4X!#<b$7@Q;}!s/$>Q7?!|Hr7>!#Ea?7?Q6zfP!#EY~!#EY~!#EY57?!#EY~!#EYM6>Q5J!#3-'C!#ET,<C!#E&HS<D!#E,/Vf0!,%m&1Vf!%{\$!#E,4S<Ef0Q7>!xG~!xGI!{D&CQ;|!s/$AQ7B!x[sA!{DABQ6nfO!{D~!{D~!{D9B!ug8<DQ!xd%A!ug~!ugI!#Se%dQ;{!s/$bQ;c!u{r!#m7'U!$_mA!#mP$[Q1\!&#U$[!s[%!x}~!x}~!x}7!uW%U!uW$!#5M~!#5MP!#cT%\!#A],F!#5U-F!#SYUVf0Q!0BC&Vf1!xA%!#\_9!y3%[!xb~!xbP!{x&hQ;z!s/$eQ;g!{x{T!xvr!$rF,52!#:TJG!t=&8sQ!,747<H!}R+Z!&2%'Z!u5%!}R~!}R~!}R=TQ;f!}R~!}R1!%>>/!#sRLf!#^a+!xPJI!}R/:6!}K';f!#?w8J!%#-%!za$Z!x^^!#g/vjQ;yQ:yQ42Q;i!#Qnr!#:>@!#K|,p+02>!#g0~!#g0~!#g06i!{Z~!{Z/9MO7S<K!#9T+5!#9TT9OO2S<LQ!#{Q942!wm`!zswlQ;xQ:yQ9TQ;k!x%r9T!#E:8GQ<H!%',4N!zs~!zs~!zs9k!#\UB!#XK9!$g@4Z!s+$[Q:BO3Q9`!%?:<!%l0D!%jiD!%iRD!%h;D!%f|[9yQ!%f9]9xQ:d!#DK-5!$\;j!~E&B!$[i8i2f4__p!%eM$f!xQH9zQ9|Q9}Q9~Q1Rf>Q!%ch&:1f@!#;I$6!#{O0!s+A!#^1B!%<JA!s+$f!#^C%q!%c_|!|y%!#5C~!#5CBoQ;w!s/$mQ;n!#G`v!$=:%VO!%1NB!$=e'\!%@[%!s5,p+04S!#F=~!#F=~!#F=7!v4,!#FB;Q<IQ!#Cd$!ve-!-\r%!v7_!y\wvQ4[!s/$sQ;u!y\x!$CMA!,Ki%O1O2S<M!%R6D!#9\D!%R$162!$yD:!#|/K6Q9hO4!&#R-f2Q9e!#{c,!&%B$!s1%g!&#{2!$w}~!$w}A:a!%RV^:cQ9o!sdE!#<5D!%Qp,:k!#:i~!#qGC!$oB+Q:1f8!#:I':!s0+<!s0+>!$=%'!%P&~!%P&&!#qoP!$m-/A!$m-$!#q{3!'vo$!#6v~!#6v~!#6v1<MQ;t!%^6Z!#321:]!~d6!%&^E!%$SC!%#WD!$~@D!$}aD!$}&D!$|JD!${j-!$z{D!#Xb%t!#Xb,!}}pc!s+$d!s+$!$zel1Rf9Q!&Q9&2Cf3f4O!$z_0:m!%[j&:m!$z_'m!$z_'mfAO2Q:1Q1!$zK&7!$-|$NQ:nO3!zU$N!v5$!~|J!#3&N!$z%~!$z%$:o!#3N/p!$yRE!,XR$!#@@~!#@@>!$nX:!$nZ%!$\$%g03KKS<O!$n\%M!$n\wIQ!$ng2!$n\GJ!s6+;r!$n4SJ!$n4'J!$n4'J!$n4'J!$n4+<PQ7zO2S<QO!$Jj$QQ;[!{Z'!$_G'<OQ<PQ7{O2S<R!sO&R!sO>|O2S<S!sO&SQ6V!sO;~O2S<T!sO&T!$29$!sO780O2S<U!sO&U!#}]'!sO51O2S<V!sO&V!sO>2O2S<W!sO&WQ!13H,!sO23O2S<!,iF%<X!#fm$!sO8<O2S<Y!sO&Y!v==8BO2S<Z!sO&Z!sO>EO2S<[!sO&[!tI>SO2S<!%BQ%<\!#6}$2!$o9;O2S<]eQ<]eg03LUQ<PQ!$o6$69Q1CO2S<^Q6E!&fh%7zQ;[O4S<_Q2UQ!s@0{!s@&`!s@4|Q6VO4S<a!s@4~Q4gO4S<b!s@380Q1^O4S<c!s@41!s@&d!s@42Q1\O4S<e!s@43Q;fO4S<f!s@4<!u+&g!s@4B!s@&h!s@4E!st&i!s@4SQ;tO4S<jQ2WQ<^O1S<k!}[;S<lO2S<meS<nQ<mQ:y!~M$!x:'!}t+L!}t+L!}t+L!}t+LO1Q2tf0O6S<o!xa&oQ1KQ1WO1S<p!xN%qpB112!yC%!t2Z!-eM&O6S<r!t7&r!|7&S<s!t/%S<t!t2_x!t,%u!t,&u!t,+v!t,'w!t,^60!t,%x!t,&x!t,+y!t,'z!$lS$<{O2S<|O2!$wz$Md!t2,f0O2Q<q!#?S$2Q:yQ<tQ<|!sO%OBS<}!tT,!sR%s!sR/wQ<{Q1CQ<}!tq,!sM%v!sM/zQ4[!sM'\!sM0y!sM'!#:r+!v12g03P`S<~!#:e%O!#:ewK!s1,JQ!#:eLLO!%&CI!+FM&=0O1S=!%&IV!x~D!#;;&=2!|O%3S=3!y0%=3Q!|G%!|D9<~Q=2!{w-3S=4!s_&4!yi&!s_@x!sZ%!+J,%=5!sZF!zy$3S=!#xk$Q=6!sZ1!#8%+S=7eQ=7eg03Qk!xp&N!xpxJ!s1,I!xpNK!xpK!/Ye,!xjTK!xj+K!xj+K!xj+K!xj+Q!#7f12tQ<p!s=6!,f5%1\!sB6x!s=860!s=%!#8M,2S=8eS=9Q=8Q:yg03S:S=:!%</%M!xT$Eg03THS=;Q2Sg031aS=<Q!'Cf$!%%O-2<!$~|'==O3S=>Q2YO4S=?O4S=@Q1RQ!t#3Q!sz$Q=<!'@L&rO3S=A!s^&BO4S=C!y]$Q!'3P0!&w4+!s9$==!,|n%S=D!%A?%3Q!${#$=DQ4OQ!}f%E!z{&=!}y$F!#T}k!${#K!$-y~!$-yD=EQ!ukJ!-/`/!uwF=D!uw55B!%^x'!zO$!${9|!&~{0==O2!%Yg%!-;bW!-;I,!ym+!#RI3!${C0W!xE0R!wS-!xK~!xK&!%K&7!&}K2!#7\&!&}4$=2!&zC$=G!&zC$!-ug&=G!uh,O2eg03UTS=HQ=2Q=>O2eQ2Sp-0Q6H!}l'?O3g03V_S=I!~50@!sG-S=JO4Q!sl&JO2!%pD,101eQ=@eQ:yQ!~E$Q:y!#Au&JO2S=K!tg&!#7g'6r!~F+L!{5N!{%HK!$-Jo!-MY,!%YSE!{%26uO2!&No'!z{Q<!xX+f!'ca$!z{:!$3\1@!#4G~!#4G~!#4GBL!#4Gu!$3O,!#4GN6r!#4G`<L!#4G'!{n+!xJ9!$490C!#4L~!#4LW!#4>5=O2S=M!zp&!#4>&M!u_,O2e!#3K&A!#496BO3Q!#44:BO3S=N!#44+N!#445Ce!#L$%g03\A!sn/!#Vs$!sq$O2S=OQ=?Q2UQ=OQ=BQ2WQ=O!#D0$S=PO4S=QeS=RQ=Qg03]PS=Sp,2fxQ1fg03^bS=TQ7xQ2U!&5Y&!s/$57!s83!s/9WQ2S!#ED+S=U!s,%VQ2UQ1?Q;SO1Q90Q;S!',k$!s<5C!s<8F!s<8T!#F^%!s<%!tE/WQ;UQ<lQ=Pp+04PQ2!#I6oL!s1,!#O3%!#I6GM!#I6JM!#I6NS=XQ7Y!#I7+!/wT'!s0$!#I7$M!#I7'MO1O4S=YQ7]Q!/BS&4NQ23g03`8S=ZQ85Q26O1S=[Q2UQ;SQ7b!-0H%!s4$85Q2OO1S=\!s7&;J!sN,60O1S=]!s7-1O1S=^!s7-2O1S=_!s7-3O1S=`!s7-4O1S=a!t=';!s/'4!s/'T!s/'K!s/'8!s/'P!s/'I!s/'M!t#,7jO1S=b!s7-kO1S=c!sl37bQ7mO1S=d!s@3;!t@';L!s/'!t-';N!s/'O!s/'!t[';Q!t#-v!vg+7bQ7w!s40x!s40yO1Q2W!{@%!xg:e!s?9!s$7S=fQ2Wg03aGS=gO1Q2sQ8SO1S=!#`2&!#bu'!#bd'!#bS'!#bB'!#b1'!#ax'!#ag'!#aV'!#aE'!#a4'!#`{'<jQ!#PD4!#N\$;Z!#NR$i!#PQ<!sB8x!s=860!s=9!sk962!s=93!s=94!s=95!s=87c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9!zB97y!s=%!#i<<!s$cS=!|^$=;Q=>!s/'AQ2WQ=;!#>,&kQ2W!#>Y%=;O2O1S=l!sH'Q!#ni%!s%$;S!#no$=mQ69O2S=nQ;SO2S=oQ6EQ!s4$!s/$mQ69Q6E!sV%!#X_$O4!%rZ$8T!u{%!sYB;Q7H!sY+F!sYJ5U!sY+C!sYJ1T!sY+=O4!uk$o!#>a-pO9S=qQ:wQ4jQ6Bg03dmS=rQ4o!%qu$2S=s!t$$!s9+Q!sU$O4S=tO2Q1HQ=sg03f<S=uQ1fQ!#An$57Q=VQ=Wg03gCQ21!#?o%!#=x$=XO2Q=PO5S=vQ!%s-&8Q=tO3dQ58g03hUS=wQ16f0O1Q16f1O!%q;'6f2O1f1f0!%va'6If3f2O2!s/%!&1@$=x!#H>$!sI,!%Ko$!s/$0!%}@$!ss$3O1!sA$!&J}%S=yQ=x!sB&4O1!t$$!&jb+i3!,@b%3f0!#HN/!s-%0i2g2b!#]l$gi2h2b!&Ro$h!s+$WS=zQ!uM4=!#mQ$g!s+$h!s+$WS={f0Q1<Q2!+sl$1O1S=|!'D#&1O!+|`&6I!sK%!uO$Q1<Q=|O2O3d!&Gy%HS=}!21}$!u&$L!+2\-g03iWS=!#lR&Q!#f`wMQ!#D[2!#DPGN!#DPJN!#f`]N!#DO'N!#DO'N!#DO'N!#lL+>0g03jbS>1Q=qO1S>2!z:%RQ2!zP$2SQ!1y?$3klS>3g03m:Q;Ug03nHO2S>4Q>2O2!&Q{%S>5!%lc%!+3h'!/4-%S>!$]D-0!wi%oQS>7!#LQ%OQ>0Q=qO4!+7_4!/7i%4!/7R$S>8!+7b,!%mp$>0g040[S>9!u;&:O2O1g041cS>;Q>0!se$g0430S><!sJ&=O3!+8A%!#m1$!{+$!z<$!+9<,!yY+R!yYxN!yd4!yYHO!yYKO!yY^O!yY+O!yY+O!yY+O!yY->Q!yL0!xs5!0@t%S>?!xs2Q!xn+PQ>>!xn:!0DR%4!0D;$S>@!xn5>Q!xa%Q>;Q>>!sv&!xO9!+>c@S!t:&Q!+>c8!s=%O3S>AQ!+>f:OO1O3S>B!sA->!sA/!s>-!+>KFP!x1,!t#%C!sg-!+>K9P!sT,D!sT-M!tU3!+>U:U!+>U6S>EO!$/=/!|?'f0!|;3T!|;xP!s1,O!|;NQ!|;KQ!|;^!0FA'!s0$!|;%Q!|;+Q!|;-F!|;C!1bO%S>G!|;<RQ>F!|;:T!{#&!1e\$S>H!|;5F!|;/F!sv&!|;3!x>0U!x>xQ!xI4!x>HR!x>KR!x>^R!x>+R!x>+R!x>+R!x>-IQ>2f1!x>51!#C5%!xD&!/D\%S>J!xD<SQ>I!xD:!/H:%4!/G{$S>K!xD+1!xD'I!xD/!#<i$!xD3!#5Q@W!t2&U!#5Q8U!#5Q'L!#5Q;S!#3z$M!#5Q5S!#5QUT!$\r,>N!t&%O!#5TDT!#5T+P!#5T5S!#5TBY!#5T8Q!#5T;!|6+W!|6xS!s1,R!|6NT!s6+>N!{fT!0O;'!s0$!{f%T!{f+T!{f-RQ>2f3!{f86!{f-!1im%S>S!{f<V!vd&X!vdxT!vo4!vdHU!s6+:\!vdTU!vd+U!vd+U!vd+U!vd-T!~W:X!}K&!1ok$S>U!}N+!&7r&>T!~W/!v_$V!~W5!wb47!wb-[!wb'V!wb<W!wb&Y!wbxU!wm4!wbHV!s6+<M!wbTV!wb+V!wb+V!wb+V!wb-W!wb:Y!wb&W!wb&X!wb+5!wb'W!wb/W!sS%!wb0!#79@[!t0&Y!#798Y!#79'Y!#79;W!#5_$Z!#795W!#79UX!#Ed2[!#76DX!sT,\!#765W!#76B]f1O2S>]!#794^!#79;!{T29!{T$>]O3S>_!{K<Z!{K&\!{KxX!s1,W!{KNY!#@}8:X!#@dU!/,4'!s0$!{Z%Y!{Z+Y!{Z-`!{Z:\!zP&!1vd$S>a!zS+!&D>&>`!{Z/`!sS%!{Z2!w:-[!w:&]!w:xY!wE4!w:HZO!#E9IZ!#E9]!/+h'!s0$!wS%Z!wS+Z!wS-b!wS:!0_?%4!0_$$S>c!wS+9!wS'b!wS/b!sS%!wS-!#4,@!/,o%4!/,o8!s=&O3S>d!#4,;[!~V%e!#4,5[!#4,C:pO2S>f!si%g!#3oD!/,U'S>h!#3o5[!#3oB!/,_7S>i!#3l;!{++]!{+&_!{+x[!s1,Z!{+N\!s6+>f!z\T\!z\+\!z\+\!z\+\!z\-j!z\:!,X&%4!,Wk$S>k!yW+!&OU&!vR%`!vRx\!v]4!vRH]!~XK]!~X^!//U'!s0$!vz%]!vz+]!vz-l!}u/l!vl%!}u0!w;3!0b@%4!0b%$S>m!w;+=!|B$6O1S>n!sH,O3S>o!'%0+!su$!s[3!wp+a!wpx]!w{4!wpH^!wpK^!wp^!/07'!s0$!wp%^!wp+^!wp-pQ=[!wp+p!w#&WQ=!-rT$!wu;b!wu&`!#6`0>Q!wj%!s=%!#4@&ef0O1S>qQ>oQ=zQ!#pT'7Q>n!#pL&6!#pL27!#pL'>n!#pL0>r!#AV&J!sP$6!2y\&<!sm$dO3Q>nO3S>sQ8{Q1=Q>n!sT$!u:3!,Z5%4!,Yv$S>t!u=+@f0!s?,O!'7+$bf1Q27f0O6S>u!ss5!/3_%4!/3_1?!#9i%!/3_&S>vg04=iS>w!#:^=!0c6%4!0c68!s=&O3S>x!#:^;a!#9E$y!#:^5a!#GeU!0c/%S>zO1S>{O2O1S>|O3S>}!#:}Db!sa%~O1S?0O3S?1!#;'5a!#;'B!0cK7S?2!#;'6f@Q:y!~t'!xF-!v_&!xG'S?!u~%!2sH:@O5S?!&h5,1If@!&kF$?5!u,&`!w-$?6!sK3=O2S?7!sK18!sK3AO2S?9!wEF!,`7,S?:O1S?;O3S?<!sw3IO2S?=!wL9!,`J'S?>!s^3LO2S??!t|1@!sK3NO2S?AQ2PO3S?B!wk01IfB!#TF,!,a#5S?CO2S?DO2S?EO2S?FO2S?GO2S?HO2S?IO2f0Q:yQ?4Q?Ig04E;p!,we:4df@Q2Xp+04]f8Q58O:S?J!sc$6Q?H!~T&!tY%d!wv$!s6$HQ1=f0!z,/!~7%S?Kp+04\Q?5f8Q29!/vN$Q2TQ29Q2X!yp&6S?L!t1$8Q?Gg04FVS?MQ1=Q!xT$!#9b+d!#9bw`!s1,_!#9bMa!s6+?:!#9:S!/:U'!s0$!#9:$a!#9:'a!#9:+?Ng04G4S?OQ=f!{a$O2O1!yd,f<Q2=O1S?PQ4j!wQ$!y~+2S?QO6Q?8!w{'!wc'!wx5b!wx/R!sp0!{A$!zI'!sh,!xW,eS?SQ1IfA!}O&Tf0O6i2i1!'bh$i!xG$<Q?FQ!xB&!#KN&?NQ!uL&A!uL&?;f<Q2AO1S?U!tS&?;O2S?VO6Q?<!#9i&|!u71!~?Cc!#WE0!u]%!t,&>|!uS+>|Q>|O3e!uB&AO2f0O6S?W!u=->Q?E!u='=!u=4I!wc+Q2!y<0!yU&O2O1S?Xf<Q2IO1S?Y!uZ'XO2S?ZO6!tX&?!s9$3S?[!x$+!sw,b!sw0S?\O1S?]!v06!#4P0c!uu1g04S!+iT$!t+$1PQ?\Q>~!+,^&!%nr%Q1P!/n%$>zO!-:?&>{!-::'!%>%e!'ME&!ts%n!uR0!u<6!0dQ$!'MD}!'U<&!%;'F!t@&!u:%:WQ2C!$Vd$O!'MA3!u;054O!'M'~!'M'C!-4K%=Q?]Q?0!{W,I!{W'^!sN$!{W%@Q?D!{W'?!{W4L!#4<6LO1S?_Q!#4&$@!#4&3?RQ!#36'LO2S?`f0O6!tA-BQ?C!tA'A!tA4N!|r-OO1S?af<Q2NO1S?!~2'?aO2S?c!|],AQ?aO3S?d!t[&?a!|=/2P!~r+!#Gg,?aQ2P!#Gg&O!#Gg1?a!#Gg'2P!#Gg/!tA'a!s}$!vy'N!vy'e!u^&2RQ2Zf:f1g04H>f1Q2XQ2XQ58f0O5O2i2j2Hr!tc$j!s+$0S?f!%;N4i2k3Hms!sz$k!tN%i2l4__rc!s4$l!sb$ki2m4Hinv!s4$m!yq'11!yh$!%=L/0!sh$n3Hf!tK%n!sSEo2H!3/@$o!sRC!s+$1!{@+!sL-122000i2p1!v>%pi2q4Hso!uJ%qi2r3Hfb!s3$ri2s3Hv!s3%si2t5Hpin!uy%ti2u4Hsc!+?5$ui2v4Hsc!|@%vi2w1T!tQ$w!$?1$Sp!,Ij&EO2!'\@,!,=o,2YQ87Q!,=b&?gQ8]O3S?hQ!,+z-!s=$!%[F$8wQ8z!'9Y4?gO4eQ!'9<$Q!'979?hO3O4S?ieQ?iQ!'92$!'8zs?gQ!'8g7?j!'8g5?jO4S?keQ?kQ!&~5$!%5H$!$|:$=RQ=QQ!$a7+Q!$a272YQ!$`V%?lQ!$_A3!$\m$!$\@5Q=ZQ!$\39!$\'4!$[{'!$[s'!$[k'!$[c'!$[[P!sA+!$[[<!$[S'!$[K4!$[C+4Q!$Y^O?m!#Ur&Q=hQ=jQ=kQ!$N2,=pO9S?nQ?jQ4jQ!$K$3!s@$O4S?o!#4Z$=sQ!$J{1!wI%!$J]/?o!$J]$Q!$Fs<Q=~Q>0Q>1Q?nO1S?p!$CP7Q>3Q>4Q?pO!$C<'?qQ!$B}3Q!$Bx0?n!#aY'!$B^7Q>9!tD&r!#Y<'!$BT$Q><!s@&s!$BOI>>Q!u20?qQ!$>wB!tm/!$>]7!te-!$>]%!t]:!t[0!$=|-!$=g7!1\m'!$=+$!$<\7!sJ%!$<'F>F!uo5!$8SA!uo/!$897!uo-!$89%!uo4!tL'IQ?p!$4x,?qQ!$4[B!tL/!$4A7!tL-!$4A%!tL2!w51!$3`,!$3K7!1ZP'!$2e$!$2=7!sJ%!$1d@>RQ?p!$-s,?qQ!$-V?>T!ua0!$'K7!ua-!$'K%!ua4!t:+!$'->>W!t:0!$#{7!t:-!$#{%!t:0!vs1!$#B,!$#,7V!vs+[!s+$!#}z6!sJ%!#}F@?qQ!#}2?>`!uO0!#yp7!uO-!#yp%!uO2!#yp/>b!sx0!#v=7!sx-!#v=%!sx-!vG1!#u\,!#uG7!0#4'!#tz$!#tR7!sJ%!#syH>j!u50!#pn4>l!u5/!#mU%!u5/!#gr$>rQ>sQ>uQ>vQ!#d~-!#dE-!#d07!-AG'!#cD$!#bn7!sJ%!#b=>!#as$!#aV$!#a7-!#a,'_O1O3S?t!sG$<!s+$!#_`,!#_V'!sM&uQ!#^\$vO2S?wO2S?xO2S?yO2S?z!#^\-zQ!#^'+yQ!#]+%tQ?xQ!#]#1!#KX$?m!#Z12_O1Q!#Z&1_!#TW${O6Q?t!#L~/`O1Q?KQ?Q!u,&!s<,!vF-eS?|Q!#YL$!#M<,<Q?w!#YG8?m!#YG-Q?UQ!#Y5&!#Wq2v!#Wq8?m!#Wq+?XQ?YQ?ZO6Q?[Q!#P%/u!#P%;?m!#P%2!v4$_Q!uz%u!uz8|Q!#OpM?m!#Op+?aQ?bQ?cO6Q?dQ!#My'!#MG6!#M@-!#M8-!#M0H!#M%H!#L{h!#Lv$!#Ln$!#Lg$!#L`$!#LW$!#LO$!#LG$!#LB+n200212b!sq%2!sz$!s'$i2x2b!sy%x!s+$b!$'i@!/5K%4!/5K84!/5KB4CO!#ok0!,{r,Cp!,q0$O1S?}!#p8S!/5KR4!/5K8!tH'!#ot:!/5KMei2y3Ww!w^%yi2z3C!0U:%zi2{4C15!#[0${i2|3C9!{D%|i2}2C!wW%}!s+-=!s+$>i2~3P!#\Y%~i303P26pB0130!ylB>i313P25!sS$!ys8!sS123P24!sS$2!t$E33P23!sS$3!sSE43P2!vB$34!tUE52P!s2$35!t#E62P!s~%6!s~E72P8!sR$7!sR?!w8$382UWpB2138i393UPV!s3$9i3:3UHD!s3$:i3;2UI!s2$;i3<4UPV!xK$3<i3=4UHD!s4%=i3>2UO!s2$>i3?4UPB1!s4$?i3@4UST8!s4$@i3A4UST!sB%Ai3B3US!s3%Bi3C3US!sN%Ci3D3MZm!s3$!0Ky$wi3E3MH!s9%E!s9'F3MP!s9%F!s9'G3MW!s9%G!s9'H3_H9!v5$Hi3I3HGR!s3$Ii3J3_H!vO%J!v{EK3_H!za$3K!sSEL3_H!{%%L!sSEM3_H!{%%M!sSC!sF+0!ss;N3_H!{I%N!sSEO3_H!{I%O!sSEP3_!,d6$3P!sSEQ3_!0Pj$3Q!uwER3_!0jF$3R!sSES2_H!sR$S!{KET3Hfl!x|$Ti3U4RODP!s4$Ui3V4RODS!s4$!{a%U!s2%i3W3HIN!t0$Wi3X4HOUT!s4$X!ulEY5Hstrm!sU$Y!uAEZ3HPB!sS$Z!sSE[3HHD!sS$[!sSE\3HPV!sS$\!sSE]2HW!sR$]!sRE^2HS!sR$^!sRE_3Hsp!sS$_!sS=i3`2R!}u$3`i3a2Ch!s2$ai3b2Cp!s2$bi3c2Cw!s2$ci3d3Hol!s}$di3e3Hao!s3$e!weEf4Eout!sT$f!sTEg3Ein!sS$g!ubEh2Lh!sR$h!sREi2L!v5%i!sREj2Lw!sR$j!{TEk4HGOT!vE$ki3l3HR!s3%li3m2HC!sm$!zZ%Oi3n2MF!s2$n!tSC!sL$P!sLH!~JFo3HR!tY%o!sSC!wiC!sl$R!sLHS!x]Ep2Zs!sR$p!sxHa!v/Hb!sLHc!xJC!v{%i3q2MP!s2$q!w/Er2M!}`%r!tRH!#6xEs3Hpb!sS$s!syHS!syEt3Har!sS$t!sSEu3Hsc!sS$u!sS'1!{s<v4El!,rL$3vi3w3Eh!s3%w!xxEx3Ew!sS%x!sS=i3y3HS!#<'$yi3z3HRZ!s3$z!t/E{2H!#8E${!u>+0!u>;|3H!u=&|i3}3Hlf!s3$}i3~2H!#5]$~i402P9pB0140i413P18!s3$1i423HRG!s3$2i433HDI!s3$3i444left!s4$4i453len!s3$5i461X!s1$!&X8$Vi472m1!s8$7i484reg!t`$48o").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x284 (memcpy returned): next_out += L, avail_out -= L, total_out += L, block_start += L (UBSan's signed-overflow
   check on it), s2 := len - L; on to +0x2e8 *)
(* ------------------------------------------------------------------ *)

Lemma b5_blk : forall regs m1 m X len L,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 20 = zw L ->
  0 <= L <= len -> len < 65536 -> L <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + L <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x288)) : word)
                      (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
                              (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L))) s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) M s6u_rom)
    /\ DI m1 M (awpost X L)
    /\ HREGS R /\ getr R 18 = zw (len - L)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 18; 20]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len L HDI HRG P18 P20 HL0 Hl Hla Hbs0 Hbs1 Htot. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (ds6u_block_start _ _ _ _ Hsc) as C152.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as C32.
  pose proof (zsl_total_out s6u_segs _ _ _ _ _ Zs) as C40. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_ao _ HWF) as Wao.
  apartF 1%nat 7%nat A17. apartF 6%nat 7%nat A67.
  pose proof (fbytes_length (arr_get (ds_window X)) (Z.to_nat L) (ds_block_start X)) as Lbw.
  pose proof (cell_write_other s6u_segs m S 8 strm (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D0.
  pose proof (cell_write_other s6u_segs m (strm + 24) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C24 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D24.
  pose proof (cell_write_other s6u_segs m (strm + 32) 4 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D32.
  pose proof (cell_write_other s6u_segs m (strm + 40) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C40 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D40.
  pose proof (cell_write_other s6u_segs m (S + 152) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C152 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D152.
  pose proof (fun x Hx => wbytes_grows (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) m
                            (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) _ (MS x Hx)) as MS0.
  pose proof (fun x Hx => wbytes_grows (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) m
                            (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) _ (MZm x Hx)) as MZ0.
  cbv beta in MS0, MZ0. clear C0 C24 C32 C40 C152.
  remember (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)))
    as M0 eqn:EM0.
  run_open 40%nat [false; false; false; false; false]
    [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
    [(18, EVar 39%nat); (20, EVar 40%nat)]
    [(39%nat, 65536); (40%nat, 65536); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63 + 1); (43%nat, 2 ^ 32); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31)]
    [len; L; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X);
     ds_block_start X] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  rewrite DeflSlow6_2_free.le_bytes_sx32 in Hms.
  pose proof (DeflStoredCall6u.aw_finish ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH m1 m X (Z.to_nat L)
                (cs_total_out (ds_strm X) + L) HDI) as HA.
  cbv zeta in HA. rewrite !Z2Nat.id in HA by lia.
  specialize (HA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
  subst M0.
  ex2. split; [exact Hms|]. split; [exact HA|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x2e8: len == 0 ? +0xa0 : read_buf(strm, next_out, len) ret +0x308 *)
(* ------------------------------------------------------------------ *)

Lemma b6_zero : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P18. open_di HDI. open_hregs HRG.
  run_open 4%nat [true] NoReads [(18, ELit 0)] NoBounds (@nil Z) X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b6_call : forall regs m1 m X len,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> 0 < len < 65536 -> 0 < cs_avail_out (ds_strm X) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
    /\ HREGS R /\ getr R 18 = zw len /\ getr R 10 = zw strm
    /\ getr R 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 12 = zw len
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x30c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len HDI HRG P18 Hl Hao1. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24.
  run_open 10%nat [false; false; false] [RVal (EVar 40); RVal (EVar 41)] [(18, EVar 39%nat)]
    [(39%nat, 65536); (40%nat, 2 ^ 63); (41%nat, 2 ^ 63)]
    [len; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x308 (read_buf returned, the copied bytes at next_out): next_out += len, avail_out -= len, total_out += len (the
   emit, DeflStoredCall6u.emit_finish); j +0xa0 *)
(* ------------------------------------------------------------------ *)

Lemma b7_blk : forall regs m1 m X len (src : arr) (so : Z),
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> 0 < len < 65536 -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  cells s6u_segs m (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) 1 1 len
    (fun i => bnth (fbytes (arr_get src) so (Z.to_nat len)) (Z.to_nat i)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x30c)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) (arr_slice src so len)) (cs_avail_out (ds_strm X) - len))
                                           (wrap64 (cs_total_out (ds_strm X) + len))))
    /\ HREGS R /\ getr R 18 = zw len
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len src so HDI HRG P18 Hl Hla Hso Htot Hcl. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as C32.
  pose proof (zsl_total_out s6u_segs _ _ _ _ _ Zs) as C40. pose proof (wf_ao _ HWF) as Wao.
  run_open 30%nat [false; false; false; false; false]
    [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat)]
    [(39%nat, 65536); (40%nat, 2 ^ 63); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32); (43%nat, 2 ^ 64)]
    [len; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X)] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  rewrite DeflSlow6_2_free.le_bytes_sx32 in Hms.
  pose proof (DeflStoredCall6u.emit_finish ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH m1 m X src so (Z.to_nat len)
                (cs_total_out (ds_strm X) + len) HDI) as HE.
  cbv zeta in HE. rewrite !Z2Nat.id in HE by lia.
  specialize (HE Hcl ltac:(lia) ltac:(lia) Hso ltac:(lia) eq_refl).
  ex2. split; [exact Hms|]. split; [exact HE|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xa0: last (s3) <> 0 ? +0x354 : the loop head +0xa4; +0x354: s3 := 0, on to the exit +0x35c *)
(* ------------------------------------------------------------------ *)

Definition b8_pc (last : Z) : word :=
  if last =? 0 then ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) else ((waddr! (AddrU.f_deflate_stored + 0x368)) : word).

Lemma b8_blk : forall regs m1 m X last,
  DI m1 m X -> HREGS regs -> getr regs 19 = zw last -> 0 <= last <= 1 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) m s6u_rom) (mkst R (b8_pc last) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X last HDI HRG P19 Hl. open_di HDI. open_hregs HRG.
  unfold b8_pc. destruct (Z.eqb_spec last 0) as [T|T].
  - run_open 4%nat [false] NoReads [(19, EVar 39%nat)] [(39%nat, 2)] [last] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run_open 4%nat [true] NoReads [(19, EVar 39%nat)] [(39%nat, 2)] [last] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b8b_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x368)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 19 = zw 0 /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  run_open 4%nat NoDirs [RVal (EVar 39)] NoPins [(39%nat, 2 ^ 63)] [strm] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

End Walk.
End FXG.
