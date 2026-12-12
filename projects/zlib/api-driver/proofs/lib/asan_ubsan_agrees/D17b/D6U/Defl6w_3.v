(*         (Part D, unit E, E9d,           ): FULL_FLUSH's CLEAR_HASH in deflate() at the state's hash_size, on the set-16
   UBSan image (            's              , item 4). Defl6u_4b's bd_b / call_ms take hash_size = 32768 (memLevel 8);
   these take any hash_size in DWF's 1 .. 65536:
   - [bd_bg]: +0xf98 (flush = 3) reads hash_size and head, stores head[hash_size - 1] = 0 (with the UBSan pointer and
     alignment checks) and calls memset(head, 0, 2 * (hash_size - 1)); the address is head + ((hash_size - 1) << 32 >> 31)
     ([addr_hs]).
   - [call_msg]: the memset call, as Defl6u_4b.call_ms. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_4b.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_3 () := KReplay.lz_vm "#$OZC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR6u!wH25Logic2eq00C8!w@[PropExec4getrK!xtD!z1>1Z!z&/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_head!ui@1C56Stdlib6ZArith6BinInt1Z3mul!sC=subC!|=x<ds_hash_size!u}\3D6S@DeflSlow6_1_free6wf_hsz!zE83and00!uf<2le!wY_7BitsLib2BR!|ie6Segs6u8s6u_segs!#3WoFd!xEy>ds_lit_buf!xG$!u&oRZ!u&y9ds_window!t-y7ds_prev!t+}head!t+}strmI!#3c>0!w^~!~~$!#9H9x00I!#9HZ6CatSim6msteps!#:9gmkst!~Ul7s6u_rom!vyy8set!yLq6ZIface8arr_fill!#Be;3nat00!#6d^6MemRel4ce!t54!y0&or!#82=3add!sC<6of_nat!sc=pow!uQ<4bool!uRa9!#>]$Tac6reg_in!yge8Callee6u;memset_clobK!u:A2!#;Lf6BR_out!#@rg;dsl_scalars!swh:dsl_arrays!{jl9TreeM!s0$tree_len!t{i9dsl_pendA!|Ff9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#D;7notK!#P=B2!vDf5cell!xyi8p!#@:%K!#6_?2!sEA1!#8Fr7arr_len!s~xget!#M?jprev!sr`Z!#4?&z!#4?q6p_strm!tkh9zsl_inpu!#?ve<DeflBlkApi6u:zsl_outA!#V:kKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!|@s3arr!#Dcycs!yk&!#62;length!tMy:cs_out_!#M`{<cs_avai!{H$!xUo<region_facts!#Vz=t!~[h6zp!#BUc!sr'5zp!#EZg!v&,8!#>o$_iI!#_j<0C4!vB&9micromega;ZifyClasses;rew_iff!xy$!sm2Peano2lt!siB5mkre!#^634Znat5Nat2Z6inj_lt!#a`72eq!#b@-!#Gh2list01I!tO5:ZM!tZ,!t?$!vk$!#i&=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wa7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#N?A1!sxA=!sx0C!xo<4find!#7U;3fs!#7r,5Lists7ListDef3nth!x;=prod!#RG]!#f5'!#<I%_free3ZRFK!t@A1!uA=snd!#l$@;bv_unsigned!|^@2!|@F8!sJF5!z<I3!{-E!t`G3!#4>A!sj7!#4>:3!u0D5Psatz!s{P2!s{K6!s{N!~cF5!sIE4!x~@!wgF!sIF7!#b?[5Hoare;ret_ok_even!#}U@3Sem7reg!#MMb7MemFill6fill!#U9`!sq'5ms_bb!spg<same_outside!#hk=N00!~uA5bv_eq!#Uu78eq_ind_r!#>C9x!#>C3!#sj,1!u\_:FillWinMemF!u_/!sH%_out!~pF6!#B@75False!#eWg:in_frange!#tJo8apart_ij!v`j5!sv$!#:Jp:zr_!#IK$s!#KRx>ds!#]U/!#V`fA!#dr,!sE%!#F~=9is_nonneg!#Kw;>pow_po!sND:pow!sJ'!z4e<disj!z6m!w<$Slow6u_8B!#g7$!|u,6u!|wF7!uLf?cell!tG-!syg!ss+_tra!#hX`!sy&@!sy,weake!#P$o5in_Fd!#AkH1!#?3J5!sOK7!#8Q76!#8Q$!#rm<ltb!uzj6u_4b>!xu$2_!#<a$!#H/`=!s|$_5b_free@!#w?&_head_eq!v7K4!#@j=3Pol!$6&A3!#]vr<!#h8%!uC$!#X3gAz!#5n3!s}g8z!#o5&!#yc;to_nat!#98x9!#^m$!#g&g:TreesRod6uAtrees_rod_clear!#d?f!#e</;got6u!t'%!wN`!u&'E!u$2!xQ&!v3o3R6u!#3F75proj1!#5|n;got!sD%!tA?2!tAprom!tA+!s~d!$#u'8IMG6U_LO!szuHI!uvo6GD_img!#;2rGD!tsp!sx$o!#GZiAcell_!#KA-".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation prob_pc := Defl6u_2.prob_pc.
Local Abbreviation prob_blk := (Defl6u_2.prob_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blk := (Defl6u_2.pend0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blk := (Defl6u_2.fpret_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blk := (Defl6u_2.d42_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blk := (Defl6u_2.d113_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blk := (Defl6u_2.d666_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation DI_scratch := (Defl6u_3.DI_scratch ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_st := Defl6u_3.psm_st.
Local Abbreviation psm_blk := (Defl6u_3.psm_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation init_blk := (Defl6u_3.init_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blk := (Defl6u_3.hdr2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adl := (Defl6u_3.call_adl ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation hdr_st_eq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_3.hdr_st_eq.
Local Abbreviation adl_blk := (Defl6u_3.adl_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret2_blk := (Defl6u_3.fpret2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blk := (Defl6u_3.g_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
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
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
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
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_tail := match goal with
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
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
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
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

Local Ltac run_open fuel dirs rds vbx pvx := run_gen_open HPINS fuel dirs rds vbx pvx.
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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)

(* the walk's form of 2 * (hash_size - 1): addi -1 ; slli 32 ; srli 31 *)
Lemma addr_hs : forall h, 1 <= h <= 65536 -> (h * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = 2 * (h - 1).
Proof using .
  intros h Hh. rewrite Z.mod_small by lia.
  replace (h * 2 ^ 32 + -4294967296) with (2 * (h - 1) * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

Lemma even_hd : forall a k, a mod 2 = 0 -> (a + 2 * k) mod 2 ^ 1 = 0.
Proof using .
  intros a k Ha. change (2 ^ 1) with 2. replace (a + 2 * k) with (a + k * 2) by lia.
  rewrite Z.mod_add by lia. exact Ha.
Qed.

(* the side goals of the CLEAR_HASH run see the address as head + 2 * (hash_size - 1) *)
Local Ltac side_hs :=
  try rewrite (addr_hs hs) by lia;
  try solve [apply even_hd; assumption];
  side_closer.

Local Ltac run4h pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs Defl6u_4b.dfC4b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_hs
  end.

Local Ltac ob_tail_c2 := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_hs
  end.
Local Ltac ob_sc_c2 :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail_c2.
Local Ltac ob_pins_c2 :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail_c2.
Local Ltac ob_vb_c2 :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail_c2.
(* ob_fbq_c2: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq_c2) *)
Local Ltac ob_fbq_c2 := intros; first [apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb_c2 :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq_c2];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail_c2.
Local Ltac ob_sok_c2 :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail_c2.
Local Ltac run4h_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs Defl6u_4b.dfC4b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* ===== +0xf98 (FULL_FLUSH): head[hash_size - 1] = 0, then memset(head, 0, 2 * (hash_size - 1)) ===== *)

Lemma bd_bg : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> flush = 3 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf64)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memset) : word) M s6u_rom)
    /\ DI m1 M (set_head X (arr_set (ds_head X) (hs - 1) 0))
    /\ HREGS R /\ getr R 10 = zw HD /\ getr R 11 = zw 0 /\ getr R 12 = zw (2 * (hs - 1)) /\ getr R 2 = zw SP
    /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfbc)) : word)
    /\ getr R 19 = zw (S + 5932)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 19]%bv = false -> getr R r = getr regs r).
(* zlib 1.4 (                 ; STATEMENT CHANGE on a code fact, as Defl6u_4b.bd_b's): before the memset the 1.4 code
   forms s3 = &s->insert (`lui a3,1 ; addw s3,a3,1836 ; add s3,s0,s3`, flush_pending+0x78 in the 1.4 UBSan ELF) for the stores
   after it (slid, insert), so x19 is written and its value is stated. *)
Proof using HL HP HWF.
  intros regs m1 m X HDI HRG Hf3. open_di HDI. open_hregs HRG.
  pose proof (wf_hsz _ HWF) as Whs.
  sc_cell Hsc ds6u_hash_size C132. rewrite Ehs in C132. sc_cell Hsc ds6u_head C120.
  rewrite Hf3 in P18.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4%nat ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T.
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T.
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD1. pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2.
  run4h_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 3)] 22%nat
    [false; false; false; false; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31)] [HD; hs]. 5: ob_sok_c2. 4: ob_fb_c2. 3: ob_vb_c2. 2: ob_pins_c2. 1: ob_sc_c2.
  lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) (Z_to_le_bytes 2 ?v)) _) =>
    pose proof (DI_st_head _ _ _ _ _ _ _ _ _ _ _ HH m1 M0 X a (hs - 1) v 0 HDI
                  ltac:(rewrite (addr_hs hs) by lia; reflexivity) ltac:(lia) ltac:(reflexivity)) as HDI2 end.
  ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [hregs_via HRG Hfr|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A, (addr_hs hs) by lia; reflexivity|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_msg : forall regs m1 m X,
  DI m1 m X ->
  getr regs 10 = zw HD -> getr regs 11 = zw 0 -> getr regs 12 = zw (2 * (hs - 1)) -> getr regs 1 = ((waddr! (AddrU.f_deflate + 0xfbc)) : word) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xfbc)) : word) m' s6u_rom)
    /\ DI m1 m' (set_head X (arr_fill (ds_head X) 0 (hs - 1) 0))
    /\ (forall a w v, cell s6u_segs m a w v -> (a + Z.of_nat w <= HD \/ HD + 2 * hs <= a) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof using HRL HWF MEMSET.
  ltac2:(KReplay.run1z (kr_t_Defl6w_3 ()) [] "#/jIp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8!sM%>O1S1?pB1000S1@Q1@g003ng005TS1Ap,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Bg0088S1Cf2f1f0O<g009NS1D!tG%9hS1Ef4g00:oS1FQ!uN$;RS1G!u<$!ua$HO1S1Ig00<0S1Jg00<LS1KQ15Q1IO2dO3S1LO2g00<oS1Mg00>9S1Np,1p!uB%OO3Q!t>$Q1Ef5Q!t4$Q1GQ11!t/&PO1S1QQ1JQ!s}&Q!s}$O2Q!su$?ES1RO1!sl/6!sl-!w6%1!w9+SO1S1TO1S1U!sy-U!sy1cS1V!sd'!s^&Wg00@@S1Xg00@]S1Y!vj$O1!sM$3O1O2S1ZO2S1[!tZ17!tZ-3O1!tB-!s^'!tG&FQ1;!u$-!u-+1!s/'!s5+!s22!to&\O1S1]O1!s$=S1^!tM';Q1^!tH$Q1<eS1_O3g00B@!y6&3HWF!wy$CUS1`g00D0S1a!u9,!ur'O2Q1aQ!v%12!s%@:!tj:2S1bO2f5Q!z{HQ1BQ1Cf8f7f6O<Q!tq%LS1cg00ESS1d!vf7!t[51!s/-!y,$eO1S1f!vQ1gO1S1h!t}1S1i!wp:!sO4j!tY:1Q1g!sR1O1S1kg00Fe!ul=O6S1l!v91Q1Vg00H4S1m!wM/7O1S1nO2S1of8f7O;!vD%IYS1p!w$M9f8g00JhS1qf7O1g00LHS1r!s2&MfS1s!s2&ODS1tf7O1O?Q1`Q1Dg00PbS1ug00Q@S1vf7O1Q1v!yP'3!sL%Q1uQ1Y!sB%Y!sB-!s?%m!s?%!uO'O3O2O2!zW$R`S1wQ1=!s%$wQ1@!s%$`g00S:S1xQ1dg00TCS1yp,2fxf=!|n:!x}8!x<+TO1S1z!wm3!wy1{Q1JO3S1|f;g00UJS1}O5Q!tF'1!tF'^!sM&~f0Q1}O5S20!uz&!{WN<f0g00V[S21f:g00X:S22!vH$sf:O1Q1RQ1ZQ1RO5O2!{~$Q!wF$YSS23!s1%Z2S24Q1df>!#8?%5g00[:S25Q1ag00[TS26f3g00\1S27f2!~C%!#7U&!~N$26!s7+Q1VQ1W!~o/O2S28f!wo$S29!~}$Rf4O2S2:!sb%f5Q27f4O1!x6$\QS2;!si$G!~{$S2<O2S2=O2S2>Q!ty%7f6f5f4O5!#;6$!s+/S2!#;K%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S2@!z[%\nS2Ag00]N!vs$^[!t^$`2O3S2B!#7e+3f1O2S2CQ1Ef?!s2%DO3!tC'31r!t,$!zW&i242m'pB0124O2i251R!s3$5O2f0Q1cQ1dQ1iQ1jQ1kQ!~#5of:f9!}`$Q!}[O<f;Q1q!xo%r!s,%!x}&tf:!}G,!y>$v!s?%!}=::!}=;:!}=7!tvS=f<Q1qf;!tv%!s,$s!s,%tf;!tv4;!tv>;!tv;;!tv5Q!#3-6Q1x!wR$!}\&AQ1|f?!}N$Q!}NW@f0Q21f>Q!}D+>!}D:Q!}?$!{?&B!}:'Q!{,'!{$%!z{%!zv&2@Q!zN+!zE%Cf1O2!zB'!z=/!z7'!z2/!wfN?f>Q1qf=!wf%!s,$s!s,%tf=!wf4>!wf>>!wf;>!wf7!s{-?!s{>?!s{;?!s{3!xaGEQ1|fC!xa]D!xa%B!xa,B!xaGF!xaYG!xaO!vk'A!vk>B!vk;B!vk5!s]-C!s];C!s]1!wHGIQ1|fG!wH]H!wH%F!wH,F!wHGJ!wHYK!wHUYfE!vM;F!vM1g00`R!#8kCHfGf=!#Fm&a]S2E!sY/fH!sR'fGO8!sK%bnS2FQ1d!sB%fGO4!s>%d>S2GfGO1!s5%e[S2H!sM'p!sM,fjS2I!tY+fH!wj$g00h7S2J!sz%g00iAS2K!x,%2JfHg00jOS2L!#>_&oO3!#PZ$kbS2M!uy$?!sw&0O1g00l;S2NQ1>O1S2OO3O1S2PQ!sP'fJf1O1Q!s?%!#<d&61x!wH$6!wH%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!u^$Q2GfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!|AGNQ1|fL!|A]M!|A%K!|A,K!|AGO!|AYP!|AN!w~2K!w~+J!w~/L!w~$K!w~+K!w~/!wG$!sC+!w~-L!wm+L!w~3L!w~AN!w~H!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!yjGRQ1|fP!yj]Q!yj%O!yj,O!yjGS!yjYT!yjO!w\$O!w\$N!w\+O!w\/P!w\$O!w\5P!wK+P!w\3P!w\AR!w\F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tW:S2Q!y6OVQ1|fT!y6]U!y6%S!y6,S!y6GW!y6YX!y6OGfR!wJ/T!wJ$S!wJ5T!w9+T!wJ3T!wJAV!x{B!tK,U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xjGZQ1|fX!xj]Y!xj%W!xj,W!xjG[!xjY\!xjO!w;$W!w;$V!w;5X!w&+X!w;3X!w;AZ!w;B!t61Y!s}+Y!t63Y!t6A[!t6>!xIG^Q1|f\!xI]]!xI%[!xI,[!xIG_!xIY`!xIO!v~-[!vm+\!v~3\!v~A^!v~@!sh$]!sy3]!syA_!sy<!wwGbQ1|f`!ww]a!ww%_!ww,_!wwGc!wwYd!wwOJf_!vi3`!viAb!vi>!sf$a!sfAc!sf:!wOGfQ1|fd!wO]e!wO%c!wO,c!wOGg!wOYh!wOQc!vVAf!vV:fV!#\XOffeQ1qfdO1Q1r!s,%s!s,%tfd!#\X%g00l]S2RQ1dffg00mfS2S!ti'!#t7$g00o4S2Tg00oSS2UO1g0102S2V!vw$qfe!#h4$11JS2W!s:/O7!y>$!t''12bS2X!t''WQ2T!s%$UO1O1S2YQ!sw&r!sc%Q!sr&r!sr6!#j8,WQ!s`,s!s`1s!s`-g013nS2Z!tY'5?S2[!sj%!v[&1SQ1t!sX$6!sV%6KS2\!sV$!sH$!sD'!#Td$17ZS2]!sA23!sA%94S2^!wmMgff!sg'<g01:GS2_!sK$!vf&!uy&!uF&!sQ'5O!#Fh'!#50HkQ1|fi!|_]j!|_%h!|_,h!|_Gl!|_Ym!|_O!y'$hQ!zw3!yt'!y5'qfg!y5/!s5&!yo/iQ!z^0!zQ-h!zQ1h!s`5!zQ;!s`0s!s`0Z!tB&!zG7h!zG&Q!zB%i!z#+h!zB&Q2]!s<2!#7|$!z8Njfi!sb'<Q!z3-!xG$!u[$!xU+!sL%!z32!us'j!vU<i!vU1i!vU3j!vU<!s`0s!s`0Z!tB&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}`QoQ1|fm!}`]n!}`%l!}`,l!}`Gp!}`Yq!}`Tl!yE<k!yE1k!yE3m!yE<l!yE1l!yE3m!yE9l!yE1m!y/+l!yE-!s<1!yETnfm!sb'!yE0!w[$r!s,%!wi&!sL%5!|r7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!|6OsQ1|fq!|6]r!|6%p!|6,p!|6Gt!|6Yu!|6Tp!xa<o!xa1o!xa3q!xa9p!xa1q!xK+p!xa-!s<1!xaTrfq!sb'!xa0!u<$r!s,%!w/&!sL%5!{R0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$s!s,%!sL%5!znMwQ1|fu!zn]v!zn%t!zn,t!znGx!znYy!znO!w}$t!w}9s!w}1u!wg+t!w}-!s<1!w}Tvfu!sb'!w}0!v?$r!s,%!vM&!sL%5!z2-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$s!s,%!sL%5!ybK{Q1|fy!yb]z!yb%x!yb,x!ybG|!ybY}!ybO!wU$x!w?+w!wU-y!s<+x!wUWzfy!sb'!wU0!uq$r!s,%!v#&!sL%5!y:+]fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$s!s,%!sL%5!xwHp+01@Q1|f}!xz]~!xz%|!xz,|!xzFp+01A!x}Xp+01B!y$O]f|!wC+{!wCW~f}Q1tf|!wC3!u^$r!s,%!ul&!sL%5!xe&!t2M!wO$f~Q1tf}!t53}!t5%!s,$s!s,%!sL%5!xPJDQ1|!vT$!xS\p+01C!xV$!w~$!xY+!s4$!x\JE!x\\F!x\O!w:QB!uF%1t!wG$!w@$1`g01;WS2`!sG$O1Q1`!sz&!s6+Q2Ig01<lS2a!t1@!t#&AO1O8!vb$!si%!z@%J!wZ&X!sW'O2S2bQ!sF%!#`a/!x3$!#nr@!yF,!tt+r!s0+s!s0+t!s0&!yRLH!yR&F!yR`G!yR+E!yR0E!yRJI!yR\J!yRK!sH%f0Q!xf%D!xf2E!xf'Q!xaID!xa'F!sd%!xa-EQ!xT=G!#tHB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#pr>!z41F!z4+F!z4+F!z4+F!z4NL!z4&J!z4`K!z4+I!z40I!z4JM!z4\N!z4S!xE,H!xERH!xE'!x8$I!xE/I!xE>K!#v9B!tNKI!tN'K!tS$!tN/J!tN>L!#r{<!yk1J!yk+J!yk+J!yk+J!ykNP!yk&N!yk`O!yk+M!yk0M!ykJQ!yk\R!#4yT!x3KK!x3'!zA$L!x3/M!x3>O!#x0A!w4%!sf=P!#x0:!xq1N!xq+N!xq+N!xq+N!xqNT!xq&R!xq`S!xq+Q!xq0Q!xqJU!xq\V!xqU!wK$P!wK>S!wKIQ!wK+Q!wK+Q!wK+QO1O5f0!sZ2R!sZ+R!sZ+R!sZ+R!x#%!$Q0&!#pu&!tb$O1O2!$bV&!$R<'2S2c!ww&!sX/r!sX-!$Rh6!#^6&!sM-Y!sM2g01><S2dg01?PS2e!tp&SO!v9$!s5$!sW&1S2f!t'06Q27g01@oS2gQ1ug01AOS2h!sh/O2O1S2ig01C0S2j!sA/S2kO2!sk%Q!sf$Q!sa%!t<'O2S2lO1S2mQ!s_%!tU,nO2S2o!tZ&aQ1RQ!sr$1aQ2mQ2i!y-%O!#\MJp+01Y!|+&W!|+`X!|++V!|+0V!|+JZ!|+\[!#JFM!z25U!#dD$!yx<V!yxIV!yx9Q2dQ!yn+V!yn%!y_5!xr0!sO'!yU%pQ!yP+!s<$S2qO2Q!xo2q!xo,p!xo1!uH7W!uHIW!uHFW!uHKW!uH,r!uH,!s<$S2s!uH5s!uH,r!{7T]!{7&[!{7`\!{7+Z!{70Z!{7J^!{7\_!{7[!xM$Y!xMIZ!xMFZ!xMKZ!xM,t!xM,!s<$S2u!xM5u!xM,t!zm>!tw$[!twF[!twK[!tw,v!tw,!s<$S2w!tw5w!tw,v!zDRa!zD&_!zD``!zD+^!zD0^!zDJb!zD\c!zD[!tn$]!w|F^!w|K^!w|,x!w|,!s<$S2y!w|5y!w|,x!ys2!tN/_!tNK_!tN,z!tN,!s<$S2{!tN5{!tN,z!yJPe!yJ&c!yJ`d!yJ+b!yJ0b!yJJf!yJ\g!yJQ!wS/a!wSKb!wS,|!wS,!s<$S2}!wS5}!wS,|!#3n3!t/7c!t/,~!t/,!s<$S30!t/4!s9$!t/&~!xZNi!xZ&g!xZ`h!xZ+f!xZ0f!xZJj!xZ\k!~~U!w47e!w4'!w1,!s9&!x73!sE'!%7'$!w:+!sx4!sF&!s&$2!sf6g!sfBg!sf,!x9Jm!x9&k!x9`l!x9+j!x90j!x9Jn!x9\o!x9O!vk1i!vkBj!vk,g01DS!v0C5flushp,2ra!v=/,2HH!un&!x>%B!sD$!tG$!sN%!%31+!%7F$]!}f%!s'$2O2S3!uI$S34!sk-Rp,1SO2S35!u6$6p,1S!%=&<!s+%PO1S36!uL$!s$0S37O2S38Q33O2S39O2S3:!t:%g01ElS3;!vW$!uh$O1O2S3<!tD%!$Dq+2cO2S3=!si&>O2S3?!t}/!$:a'O2S3@!sd'X!sd0A!sd&BO2S3C!sd0!%7Q+S3D!sd$!t|'EO2S3F!t91L!sS,G!t9'!$PN,2S3H!sd&IO2S3J!sd1[!sd,K!sd'!s:&!w$4\O1S3L!vg,MO2S3N!t'&OO2S3P!t'/g01FHS3Q!yM$!t1%R!t1&!s;+Q2!tp$S!sk&TO2S3U!sh/GTS3V!sh-WQ3;!sh$!s;'!#@\%2fO2S3XO2!sp&YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!#4%$34Q3a!#3LH22!#3L$20!#3L^21!#3L'o!#3L/o!#3LH23!#3LZ24!#3LM!v6&`Q3:Q3`!v?J6!v?&4!v?`5!v?'23!v?/23!v?J7!v?\8!v?O!v6%`Q3?Q3_!v?J:!v?&8!v?`9!v?+7!v?07!v?J;!v?\<!v?O!v6%`Q3CQ3^!v?J>!v?&<!v?`=!v?+;!v?0;!v?J?!v?\@!v?O!v6%`Q3FQ3]!v?JB!v?&@!v?`A!v?+?!v?0?!v?JC!v?\D!v?O!v6%`Q3JQ3\!v?JF!v?&D!v?`E!v?+C!v?0C!v?JG!v?\H!v?O!v6%`Q3PQ3[!v?JJ!v?&H!v?`I!v?+G!v?0G!v?JK!v?\L!v?O!v6%`Q3UQ3Z!v?JN!v?&L!v?`M!v?+K!v?0K!v?JO!v?\!%7aN!v6$g01H_!#In]!$ky&YO1S3bO1S3cQ1Jg01J4S3dg01JPS3eg01K;S3fQ3c!sW'!s%$3cO1S3gO1S3hO1S3iO1S3jO2Q3;Q1nQ1GQ18O1S3kO2S3lg01KSS3m!vM&3fQ27Q3;g01L8S3nQ3cQ1ng01LZS3o!w<$nO2S3pQ3jQ3kQ!s:%!sr%qO<g01M4S3rg01MTS3sO1g01N@S3tQ!s3'`S3uQ1u!s3$O>S3v!s3+\S3wg01P@S3x!s;'PkS3yg01QJS3zQ3zg01QjS3{g01RJS3|!#t8$S5S3}!tk,~g01SXS40Q!s<%!tm$41O4g01T?S42O7g01T_Q!t6&Q3{O2S43g01UAf0f2Q3oQ2Ag01V3S44O2Q1D!s6&Sf0f2O2Q44O!wP$W?!tE$Rf1O3O4S45i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q3lf0i2:7__arith!s<$:O4i2;7liafas!sO%;S46O>Q2J!yg%g01W^!tH$ug01X;S47g01X!$WP$uO2S48Q3cg01Y7Q1B!z=%2sp!zB1O6g01ZIS49!s]%!|U$RO4S4:O4S4;O3g01Zi!sC&4;O3O3Q1!|m%a!#Mr'g01[FS4<Q1;f0O2S4=O2S4>Q3;Q4=Q28O2O2S4?fnf1!}8&2S4@O2i2<2Hx!|I$<!s+$6Q1<Q4?!#}J-2!$%o1!sQ$1126p,6MEMSET!~8$p+02Q!$Zd,RQ1[Q1_Q1JQ3dp-0!xr$r!z@$Q!zH,\0S4AQ1uf1O2S4BQ!zH,\NS4C!y3,yQ!z9$Q!z4$]2S4D!sB7Q3w!s=9|!tM$!z]%RO2S4Eg01]VS4Fg01^=S4G!sA$3O2S4HO4Q42O7S4Ig01^`S4J!s{7f3O6S4KO7Q2NQ3zO1Q4IO8Q43Q45!z7%!z'%!yz%i2=4__x1!w+$=i2>4__p!s4%>S4L!v?&!xD&R!wg%Mf!#X2%!$0\$S4N!#5U,=!s+$>S4Of0Q3E!w@+fAO3!{#%i2?;!z}&_de!{a%?!wV/g01_DS4PQ3sg01_dg01`PS4QQ1uQ2UO2S4Rg01a9S4Sg01aeS4T!zC$RQ!sJ&YO2S4U!za$bNS4VO2O2!xS'O3!xU'Q!xF,Q!xA9Q!x<^!%uB'4WQ4FQ!x++Q4KO7S4X!wd+!ss@4EQ!xy$c:S4Y!t+-WO2S4Zg01c]S4[!sP$HQ4WO3S4\O3S4]!t<&!xg=!x_%!xW%!xT1!u0%f0O2!xL%^!#Y#&!$,`$Xf!%wp-4_!#;3$!xn3f0Q1b!#oX+p+02J!xo'!x`5!};9d@S4`!uR$!}A$2O2S4af1Q!#8r%O4S4b!x0Z!|I:4O6S4c!wY@g01d^S4d!w:'!w\$4ZQ!}`&2!v7+eO3O3S4f!x/%eAS4g!sQ&10Q31O1O3S4h!wn'7S4i!y%J!tI5!xo%e!xo$O3O3Q40Q!t<,;O3S4j!y#Ji2@4__x!#@E$@!y51uQ1`f!%o?%f0!x~%f!#g~$!#b-%4k!#\#$f!%oV'Xf2!yD,O2S4lO2S4mQ2=!yL6@!yR+3D!yR,!#3I-4!yX5!yO3!y5'!y0,!}{V!}-$Q4E!}k'!sSD0Q!w%,7!w%;!#6F'Q1R!#BR%R!v$$O2f0!uP-;!#<8%!#;p+!%sO-[O2S4n!s[$2f1!u{&!wf&!|U4Q!|P&af1!|U&3O2S4oO4S4p!#5Uv4H!vX$e!#:K'q!sVBe!v[$!{;;!|d%1!|d+r!{K&S4sO3!|K-t!#;4+!~P:!tV[rO3S4u!t;-!#6RG@i2A4__x3!s4$AS4v!wi,!xt$f0f1!xr$f1!|]%4l!#JW$S4w!sH&1!#5I$xQ3;f2!|d-!x1%y!#K-&!|S8AS4zf0!|S-!#Bc$3O!%zB+f2!|]1!#Kr%!#BO&2Jp+02O!z703eg01edQ1~!#IS%!#@C${O2p+02Ip+02Lp+02K!#8>$@!#OkISQ1MQ1{O1S4|!#C6%}!%~Y0_!%~K%!#{V+<g01foS4}f1Q1LO2Q!&55$`!#Ne8U!#Ne4!#nI$gYS4~f0!u\,4ng01hdS50Q1RO1O4S5!%f{$1inS5!u^$Q!sV1O4!t9$!#Ep,Rf0!#Ep'!%>Q+2!#F-,S5!tZ/!%XA,i2B4me!%{a%BO2i2C5regs!s7%C!#w'J2TQ!vi%!$Hs2!v5$!vS%!&6'$I!&&M$54!va&S55!vd<V!vd8Q!v?$Q!v:%R!v:CS!v:/!u|;!ut'!uk%!uiJU!#VI%S!#VI_T!#VI'R!#VI/R!#VIIV!#VI[W!#VIM!v&CV!xm&!%\}1!xJ>X!xJET!xJCU!xJO!u7AW!u7&U!~i12Q!&26'!{722Q!{%+!uZ31Ef4!#Ky$!u`$Y!u`EU!u`CV!u`M!z|J!$JV%2!$JV_2!$JV'2!$JV/2!$JVI2!$JV[2[f1O2S56!{#K!u|;4!u|/!xe'4!xe<4!xe@6!xe$!tc3!x\3W!x\CX!x\G!uF8Z!uF&X!uF15Q1~f1!uF75!uF@7!{,-\!{,94!t#$!uD,Q!#:g'!ug,X!sI1!ug5Y!#:_73!$jv?!#:9K!$Jo%2!$Jo_2!$Jo'2!$Jo/2!$JoI2!$Jo[2_!{P%7!{PK!uv3\!y&&Z!y&17Q1~f3!y&78!y&@:!{J%7!xy84!xyC[!sI1!xy5\!xy86!xyD!u6-9!u6@;!{:-`!{:<5!u?C\!sI1!u?5]!u?87!$s2A!{8H!$Kc%2!$Kc_2!$Kc'2!$Kc/2!$KcI2!$Kc[2c!{8%8!{8K!xG';!xG@>!zW%8!x>88!x>C_!sI1!x>5`!x>8:!$xJB!ux1D!ux&d!z7<9!twC`!sI1!tw5a!tw8;!$sB?!z5H!$LN%2!$LN_2!$LN'2!$LN/2!$LNI2!$LN[2!$LNN!yr2A!#3;,f!x&<<!x&Cc!sI1!x&5d!x&8>!$xFA4~f=!tICd!sI1!tI5e!tI8?!$s4=!yKH!$M?%2!$M?_2!$M?'2!$M?/2!$M?I2!$M?[2!$M?N4~f?!wNCgf@!wNAh!wN8B!$w\?!t%%hfA!t%Ai!t%8C!$sR:!xOI!$MU%2!$MU_2!$MU'2!$MU/2!$MUI2!$MU[2!$MUN!w-%jfC!w-Al!w-8F!w-:g01k?S59Q16!s^$1!#@{$!#@`%6f2O1!uQ$!&E<&4<f3!#~6$<!&Wk$O3S5:!sx%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!uf&S5;Q5:!sB&4O1!t$$!sB&g01k]!vu&3f0n20010!s#$12!s-%0i2D2b!v?%Di2E2b!#wp$Ei2F1n!s1$FQ!uO45;!un$D!s+$E!s+$Ff0Q1;Q1|Q4|!#`x&{O2!uD+!sC%!uF$Q1;Q4|O2O3dO4i2G1HpB212G!xE&!&_{%{!&j,,{!&j,$4|O3g01lAS5<Q1<Q4|!sV$!{5230f0!yf$!#GS0KQ1~!&LA%S5=O3i2H1b!uW$HfBQ1|f0O6!|%5o!|%&m!ss1JQ1~f!%<J$!ta%_S5>!|yF3!$K&%3!$K&_3!$K&'2!$K&/2!$K&I3!$K&[3!$K&IfKQ5>!u}>1!vu&o!vu1L!#Tc3!v6Q0!v6+n!v60n!v6J2!v6S1EfN!#?>+33!v<AfGg01m9S5?!zs6!v0&!zt&5=!#7&WofG!uw&m!uw0m!uwJ1!uw,9Q2:Q!&ff'N!&ff<!vGKM!vG-2!vG9f0g01mT!#8\$G!#<v/4PQ48Q!$2z+!sA'1[O4Q3rQ48O1S5@O3S5Af!uK$1!$2v/f0!#pI$0Q!#u_$!$#22!#u^6!#uDD!#sJ'g01o2S5B!sM;!#~|95O6S5C!#s#J!s+$A!s+$!#|P-uQ4wQ25Q1`Q!#rX4Q1Xf3!#|>-!s$%f!}a$!wD+!#rf/!s+$>!wR$oVS5!#|F,f3!vn,2O5!#ri-g0203S5EQ5A!#P%$Fe!tw$!#rz%O7Q2IQ5A!xI&O3Q1<Q!sT$Q4=O2S5G!u8&!wy-!#t/%!st$H!#{C$5H!x,'5EQ5@Q!s>$!#=N,32f2!#=8'f0!sw92O2S5I!sw&I!sw&fTf3!#{_%4vQ!#u`75O!#u`Df0O1!tj'IO2Q5D!tm04f4!tm-n!#<|&0!sc$Gf0O1n21!s<'211000!s'$!sF%!vi%!vX$G!s}01!#?~;21AS5J!$D'bUO1Q3c!$%s&eQ3f!s=-!$#}%!'#f&nO2S5KQ!$CI3Q3n!s[+!sS'!#>f%!z['!$Cd$Q3pO<!$'%C!#}0@WQ40Q3~!$5W'!$&;95K!$%{&!x<&;!uZ0!$FH$3jO1S5L!$F0/1!&}[$5MO1S5NO2S5O!uh9!uH'Q5LQ5N!ug&!sX%P!u\c3~Q!$E&'!sy%Q!ugDO!ug3S5RO@g022VS5SQ47Q48!wm'g023c!$C6>S5TQ4:O4!s]&3cQ!s7&S5UO2Q!z6a3cQ3g!wU33g!wM04O1S5VO2S5W!wEB3gQ5V!wE'!sX$X!wEp!sy$Y!wEDW!z-AgQ!y~'5V!xA&Z!uO:!uF$5X!yn&!yce5YQ40Q!yXFZ!u93O@Q5SQ5U!xt'g!xt'!xqd2Y!#3|3Y!#3w+W!#3r%[!#3r9YQ1W!#3h&W!#3cnZ!#3cI[!x[45R!vK%!|u&Y!vH'Q!|>gb!vK3!s8$!#7D+!'9D'5\!vX&]!yr:bQ5\!|:'\!vXn!|:&\O2!v`J]!v`B3b!v`o2U!z,4U!v`,R!vS&^!z,:UQ1RQ4{!y}mE!vCJ^!y}CU!y}pcQ3h!#7=3h!#7=/SO1S5_O2S5`!#7=BhQ5_!z%'!sX$a!#7=o!sy$b!vaD`!#7=@h!#7=+_!#7=%c!uO:!uF$5a!#7=lb!#7=Ic!#7=Bh!#7=k3cQ3i!xq4i!xq0\O1S5dO2S5e!xqCiQ5d!xq'!sX$f!xqp!sy$g!v^De!xqAi!xq,d!xq&h!uO:!uF$5f!xqmg!xqJh!xqCi!xqpjQ46!vC1j!vC+3k!vC&i!vC:!$f+$q!vCl41!vCJi!vCCj!vC/?!#\pR9fQ!#Yw$3!$}R/3!$}R0S5jO2S5k!#Y}:!$}X'S5l!#Z$2X!#Z$TS5m!#Z'2W!#Z',!$~45S5n!uu&!'@fDQQ5k!'@gS!vJ'1qQ5kO1Q1r!s-&s!s-&t!s-$O?S5o!#jf&uQ1v!sD&!'5P8!sC&!'1K5!s@&!':<0S5p!$Jd$m!u]Fp+038!x8%!ub$!'%K0!uE$!ug++038!'%Q,!sC,!s?$!&4E$G!s3%!%s;$R!sL'!%7H,!&W411o!&C@$g025<S5q!se&!&CH&1!%O#,!sC-!&a_%!&o?/!t7$!s<&J!tj+!&f_,!tX3!&bJ4!zb%!$1F@!s$%!yWGS!|@&9!|@09!#c92;f0!w<6;!w</:!w<2<!w<';!w</;!w<2<!w<E!vr&;!w7?;!w7?<!v{/<!w76<!w7D>!w7J!uv-=!uv'<!uv/<!uv2=!uvL<!uv?<!uv?=!ub/=!uv6=!uvD?!uvF!z,GW!z,&=!z,0=!z,8!vg'?!vg'>!vg/?!vg2@!vgL?!vg??!vg?@!vS/@!vg6@!vgDB!vgH!u['@!u[2A!u[L@!u[?@!u[?A!uG/A!u[6A!u[DC!u[D!yBG[!yB&!&;A/3A!yB8!vL$B!vL2D!vLLC!vL?C!vL?D!v8/D!vL6D!vLDF!vLF!uL-E!uLLD!uL?D!uL?!&6:-3E!uL6E!uLD!&6T@!xpI_!xp&!&:_/3E!xp8!v='G!v=LF!v=?G!v=?H!v%/H!v=6H!v=DJ!v=D!td7H!td?!&46-3I!td6I!tdD!'Gv@!wyGc!wy&!&8L/3I!wy7!uU5J!uU?!&00-3L!uU6L!uUD!'EM@!tB6M!t-/M!tB6M!tBD!'D{>!voGg!vo&!&5P/3M!{j8!u31O!tw/P!u36P!u3D!'BR>!sn,Q!t&6Q!t&D!&/j:!v5Ik!v5&!&2l/3Q!v58!t_$S!ts6T!tsD!'?N<!sl,U!slD!'>o:!u_Go!u_&U!u_0U!u_=W!t]D!'<9:Q5?!'P>2r!tY+!tT%X!tT0X!tT2S5rO8S5s!v:$F!&fp%1SQ5rO4S5t!s=$GQ5rO1S5u!s4$R!&gc%!#7YIXO1O2S5vO7S5!$v5$!#3J3X!#3J'S5x!~12frO3S5y!x%%!tj&2KO3S5z!s:'!v[1S5{!v^2ft!v[:S5|O2S5}O2S5~O2S60O2S61O2S62O2S63O2g026a!x_05Ap+03Y!w,-5rfMfZ!w%$`Q1ap,1S!$/d+38!}/$5F!$'64f2!sK%2!$&1%S64!$%A$f!s3$5Q5D!$&q3f3O2S66Q3;f3!s]+7g0288S68!%h[13!+%8$2S69O1S6:!%$h%27Q69!s>%;Q68Q2lO1S6<!sD'mO2S6=g028]Q1WQ3!t1$>!#lB&WO!%8f%!s?$!s<&33!$/D,000S6?!%%|&WO2S6@Q3dg029E!sw%!$B'$!$AD$I2HapB012IS6AQ!sP$!t-'!s{/!sF$B!$1;/1uQ4PQ3sQ4SQ!%8m%QQ1uQ3cO2S6C!s:0!zZ&O2S6DQ4RO3S6EO3Q4VO2S6F!sn:bO2S6G!s:'U!s^&HO3S6I!sa&J!#_l&O3!%9l-!%'W$!s+$!#_|%f4!s<04of4!%5;,6K!s5/O4f!sj1!sp4AQ1uf4O2S6LO4S6M!sd/!t8+!sV-aO4O4O4!%+{w!%5k&5M!v~%NQ4F!s<'zO2S6O!#bB&!sn@6O!%'c+6NQ4]O3S6P!%+m+6Q!%+m+!u4t]O2S6RQ4FQ!t|WR!%K-&7O2S6SO3S6T!u/+!u+C!$:a9!tLAT!ty$N!tyH!vq,!%/V'HO3O3S6U!sl$R!ty6!$<'86O6S6VO8O8!$<,Ni2J4__x4!s4$J!$<;5!#66&f2f3!#5g$3Q26f!&FV'Xf0!$4a+O2S6WO2S6X!#H@'af2!{r%YQ3;f4!sb%37!#DO%2!%uA%f3!s:$f4O!%:}&4!%0y%!sz$ZO2S6[!+'2$f7!#4z-!#41,!$=L4J!s+$>f0Q5D!$bC,p,1S!$=\,5f8fbO!v@%:i2K7__sat49!s7$Ki2L!s7%5!#k0$Li2M5cstr!s5%Mi2N4cstr!s4$Ni2O3Hi!$P8$O!$;D+!vY$5DQ5D!$;,8S6\!$QD,!$;0%!sI,Q2MQ5FO1S6]!$?,/g029iS6^Q5!#VT$37O3eQ!s6,2KO3e!$=]&LQ!%J0$!#f:&1XO!%D=/S6!%NR?!%H{\4K!{iG4HQ!}S%`Q4FQ!%Bv,!%BsH!s]&!%BDJ!{O1`f1!%B3'37O!%B+&!s:&1!#3A%a!%Aj8>f0Q35!vs<bQ!%}b+2KO2S6c!sn$eO?Q5?Q5tQ63g02;9!#@I0Q5rfI!#@E$!$Dt$0O2S6d!#@551!}L%1!#?V'e!z2&1O2S6fQ2M!sX&!&#731Q!+>@+S6gO2S6h!#A++!sU-1!+8z0!+By-PO1S6i!&#f56jO2S6k!~F$1f0Q64!zG&!#>`=6CQ6H!#>7%!sB4!#>%,6D!%H3$VO2!#=x>a!#=?'!#<[&3!#=I/6L!#=01!#=z,!#<}~11!#<}'l!%C2/!scB!%AW,6lQ!%B^/!#:fw!|a$6l!#:fNlQ4uO3S6m!%Sy/!tn,g02<[!vmm!#3@&!#=x$6gO2O3!vpZ!sl,jO2!%EC-6!#<?P!#<7$Q!#<-43!}`,26f3!%EE'!#;J%6a!#;C/4yO2S6nf1!#<7+!#<%$6gO!#<x2!u$$2O2Q5D!#;aL!%1%-!#;R,p,1Sf2f^O6!#4u-!#:n,65!$O+&!tb$6h!u,$3;f4Q!~L,!$O180!$O1B6_Q6bO:Q5?Q5uQ62fE!s1$wQ61g02=?S6oQ1d!#6#+!#RD?5v!#O\,!sP+!#Oa+!&2_/V!sh+1oO2S6!&Vv%!#P#%64Q!#OV&67Q6:Q6;Q6<Q6=Q6>Q6?Q6AQ!#Ll4!#55'6J!s/'F!#4\-S6q!#KY?5!#KY25!#KY-rf2!#KYK5!#KY%5O2S6sO4!sp1t!t826L!sF1u!s5/!#5oF!#J&x!#6%$!#IwVl!#H&&W!s/'!#7+$SO2Q3~O3S6vO3!#6J~1uQ!#ID%!#6JQ6v!#4}$!#Jj'!#I|D7O6S6w!#I|R!#4c$i2P4__x5!s4$P!#AY0!#4}0!#IC&!#I^/4!yw%xQ3;f5!#I9+!|f'Vf2Q1!#@1%y!#5Q0[!$\;$!+MJ%1Vf3!sP&f4!s+$8!#IhQP!#In0!~E,!#5G'!+V?+!#I}/aO9!#5M,K!s+$L!s+$M!s+$N!#5_-!#I%@!#Hy1!#Hd$!tY,6p!#Hi+!$Z{cFQ4W!yp'!$89:!%h#+!#Nm+!%^22aQ27!#Z''!sN-eS6z!#Je2!#oa+p+01HO!%h%NQ!%g]\c!#>PI!~H&e!~@&{!#>V%!#JuR!sv3WQ6{!#ER$!#K3R!%fIBf!$ac$!#KC46yO2!%f+CG!{9-!w^1!$en/fA!#K<%xQ60f=!s1$yQ5~g02>RS6|!#oT/Yfrf9g02?eS6}Q5AQ1l!s='ZQ1uQ!#KT$6eQ6fQ5EQ1lf2O2f0Q64g02A!$8N+!$;73!$h%&p-0!s%/!#3h+!yE4!#:y34of3!#I1,!%nQ,!#IZ'!#Ij,a!#IF~uQ1\O2S6~!#EO/S70!#IDM~!%eM98O2S71!%mm'!z{5!#:&95C!s@;6V!s@<w!s@;!#9a98O6S72!s[<!vm9!v5[71O3S7!uz0!te:9O6O7!s$+!$sPSi2Q4__p!$o#$Qi2R4__p!%gk$Ri2S4__p!#^k$Si2T4__p!#;u$TS74!{6<!#;f$!$vs-m!#;E%f4Q25f5Q25f6Q25f7!#U7'!%-n%!#JN&2!#J0$75!#;W$O!$-H'!#;U?>!s+$Q!s+$R!s+$S!s+$TS76f0!#VK+!#GD'5!tA%5Q3HO2O2S7!t_,!&RO'!sK-N!sK%8!sH&!&Qf'f5O2S79!sL&S!tz'S7:!sr'X!sr4A!sH%;!sH'S!sH4=!sH%!&-b%p,1S!sC-!&-I$7=!#Xm&!'D~&!&XM49!#WN/7>O2!t}%?!sp$!s]$!#7#$!%uV45f2!#>`/?!v<-bf3O2S7@Q3;f3!sl,!sG'!t}$!#Nv'!t}'A!sg-!ug'!sK,!ug&B!sK-X!sK4!vV&C!sK&!#t+&!&1R%7D!xT6!sc,!xT&E!xT6!sK,!xT&F!xT4!ug$G!sL&!xT+!s$'S7HO2eO8!#Aj-5Q5D!#8{%4O2!#P7J0!#P71O6O6Q5?Q5zQ5}Q1!y#-Q4=!u,$Q4=Q6cO2O2f_f1f7!}3%!$z5&!sl%Q5ze!sl${Q5|!sl+!#C%+!sq-!vF%!sq$3!sq9{e!#zu$f_f1Q4@!sE1!#MN$!s$,Q1`Q!#}j$!#}Y$!#}QT!#~1$7I!$6,67I!#}E%Q60!wT,e!$%QFrQ5rO;ei2U3BG!+l?$Ui2V3BM!#J,$V!us%n2!#Tk$010121!x-/i2W3BMS!s3$W!sSEX4BagF!s4$X!sTEY4Ble!#jz$Y!sTEZ5Bpend!s5$Z!sUE[3Btl!s3$[!sSE\3Bar!s3$\!sSE]3Bsc!s3$]!sS'1!sS6212G!zM$oQ5pQ5?!x~&Q!+&qDp!$YH$O2S7J!'o7&!s;/K!'xM-Q!'y/:!sW-L!'y5'!s;-MO7S7N!so/!#Me+!so-5jO2S7O!zh'jO2O7S7P!s^$Z!tO&!'iX5!t7'6S7Q!sR$\!sR$!sI$!sE-4S7R!sE$]!sB53S7S!sB$^!$YnT!sk+<S7T!'=V0!$]C$!v$'Q5j!sT-5S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2Q!#]F-8!x9?7JQ7Kf9!#>k'!#8\+!#]F/!se+!#S^+!xs/8!wp%[!~R'!#]U8!$,^3<O!$,^$7\O1S7]Q!$,^'7\!s>%^!#^+G1!#l>6!#l''!#kz,S7_!$'Z9gO2S7`!#lW,EO3S7a!#lZE!s+46Lf6!#^6%6O2S7bO4f6!#JE,6!sT1s!sC2!#^?+7c!#_E,!#Js&2Q4o!#Jsz!$'&/2Q1T!wK%d!#\&G7dQ40Q!$&y-7e!$&y}9O2S7fQ4FQ!tnP!#IV$7f!#S],~!#_j~!#Tz,7fQ4u!#_=1!#`JF7f!tkL!stA~g02BKS7gQ4u!tN'!sw'72!#`H$!#`JT!s+$Pi2^4__x6!s4$^!s+$!#`P7!#`S$!#`8-6W!#C;&h!#40$f4!|F%iQ3;f6!#`]2!$&i$O!$'I/5Q4yO2f6!#Wb'6Q6Z!#H'$O2S7j!#@3$f5!$'_%4O2S7kO3f:!#`l7!#LC<!#`r-^!#XQ'!$'h/!&yz,!#5u,AO1O!'>I,!#a21?p+01\O;!#IU,!#a7v!#7i57JO2O3eQ!#_K&!$&_r!{|A!&A2$!&LL/!{G,I!&KFR3;!&Pt%!%Yd$N!$%e8>!#:~+r!#ap9!#SS<!#9i?7`!$#%,!#8~'!#8|C7bf8!#8N,8!sC'AQ1uf8O2S7l!sG/O4f2!sl1!sO$7O2S7m!sp2!#q\66L!#]=38Q6s!#J<$S7n!#dLZ!#X`8:O6S7o!#coG!#9k'H!#9k$p!$;C&MO2S7qO3S7r!#dw1S7s!#9WY!t}:;O6!#p-GN!#7o'!t\0t!t\q<O6S7u!#gLP!&P['4O2S7vO3S7w!tx6x!txq=O6S7y!#;JI6S!t_2S7zO7S7{!tbq>O6S7|!#;XAR!tW2}O7S7~!#<T_4eQ7gQ7w!#<O2!#67n!#q/$r!u,'80!u{;?O6S81O7S82!#n4Z!&W3$!#n4/S83!#>k&!#>q^!#>i$i2_4__x7!s4$_i2`4__x!#ZX$`!#81%B012Q!s+$!#Uo$!#U;$Ti2a4__p!#?Y$a!#7_M1`f8!#>g%7Q3MO!&W&'84Q1`f!,G&&7Q4y!sB-5Q1`f!'8x%!$Ds&!#?H$!sI+6Q1`f>!sI&8!$=#-S87Q1`f@Q1af8!s:+8!#@#%6!st&8O2S8!$~Q%!#v4+f8O2fCO2S8!th,!#AF,!$U^$!#q]/!s+G!#@nH_!s+$`!#<-$!s+$!#fQ5!s+$af!&`E$aQ7>!#bb%S8;Q35Q3<Q3DQ3K!'9n,!$FM,!#Rr%!#AQ4!#Aw/9O1O2!#=Q+bfjfrfvfzp+01Tp+033OE!#=c-p+02?!#sx$7NQ7Z!#Rn4!#W107LQ7M!#Rd/X!#Rd6X!#Ay,W!#Wf/!#R_$8<!#R_?7]Q!#R0R!#Qg4!#Q\-!#RB%Dg02C2S8=!%,n$C[!si$WO2S8>Q4R!#qy%!#R%U!#tx+!#Q|5!#QU/!s+/6L!#R1:!$2Y0!#?RB!#PN~11!,e~$2S8?!#PSY8?Q7!#PH~!#PH+8?!#PHX8?!#PHh71Q7g!#9g+!#PCk!#8P$!#84%!{k8!#Oz$!#Oq&6!$$5$!#O7+f4!#O+zX!#O+0r!#O+D>!$M[$!#O+~5A!#4127L!#O#$!$1EfZQ4FQ4Z!#NM'!$1E=WQ1W!$1;:YO1!sD$!$Tm3B!#6S+n!#N9s!s/%8=!s+$>Q4UO3!#5P%!#NO:!#LZD!#J}D!#IiD!#H9D!#FwD!#Ehhv!#EhI!#DYKf!#DC1@!#DCl!s+$_!s+$!#D3A!s+$!#D'N84Q85Q86Q87Q!#B_+f8O3Q!#B>,89!#B2~!#B2Q!#A}%@!#A}_r!#A},X!#A},n!#A}&P!#A}9;!#A}%PQ7YQ5<Q1!'mv/!#qZ%8A!s>$RQ1dfR!#qU1f0!#qI%!$x}-8O!$x}18BO7i2b1z!x@$bS8C!t;&!u@,8Cg02DDS8D!x7$!tA,!uQ$!tD;!t>+O2O!#K+$bp+027!'#H/1JO6!sr,8!#sg2!vl-W!uq2O7!s7$`Q4M!#DV$!%K}+2O2!vO'A!#Bx$D`f1Q1ZO2Q1R!sq0:O1f1O3!$#{'2000!{&$!%P:$U!&wm/6ZO2!uX$O!$1x$bg02E=p+03;fT!$Rz5!t83O2Q1Zf2fDf@!#a,b!',b+!#a8ZFQ4\!#3I'E!sVB\!sV$!$Z;+!#aZO4^!#Mn&RQ4_O2S8FQ1aQ4!'}|$!',_G36O3S8G!#:Z4!#;++!'3},m!$E1s!''n+8@!$CBX4k!#5:%!y]'!'&'Vm!$Bz11f0O>!~C6!,uE0f1O3g02FX!sD/Z!'#m&!zBg8E!y#S8F!xe5Q!xO81!#?b9!#ND&g02H4!s-&]!s-%I>!$KL%Q6D!#?uC!'&1[4I!|CBHQ40!#I3+!#J%a!#?3$!#J%4!tkae!~0-!#>xN!w\,!#7#+f!#T-$!#=o$2f3!#YE+R!$m9'!#sK$!#=T@!&2W/!#;8-<O1O2f3f2p+01O!&5T0O5O6i2c2Hi!to$ci2d1!s1%d!#;d9!#:~-BO7ei2e2C!'H>$eQ8A!#::&7Og02I\Q!#9s-!|j-S8H!$9O$7QQ7Xg02K9!#X>1!$-x<p+023!#XJ/!$<7&!%33+N!#Wzb!$ai9!#V/%Mf4Q6K!%,:,!s+&a!$oM<!$MP-!#VG~!#VG<7p!#V7S7r!#V+~!#~n&p!t`IrQ!$`/9!%&jT!s+$!%&b?1!$lh/1Q6WO2S8I!}a%!sH$3!$kU+!%&4$MO!#}}13!#}l$4O2S8J!s:&4!sN$!%&>b!#Gy3!#U21<!%&C&!s+$!#U,v!tO'3M!%%?'!s;+g02LPS8!%%I6O!}c,b!#?T=!%%H~!%%H87qO3S8LQ!$]QV!s]&!%%He!#lJ+!#A+'!s:$!%%E<K!vo>a!'|'/8K!so&eO=Q5?Q7RQ7WQ5<Q2dQ2fQ!#8?,!'zi+!$A>7f0O2S8M!#Av$!s3%N!#Kp%2Q8!+6[/37O1O1S8O!t,+!#Li$!t0=8MQ!st,!'z'%fp+01F!#L_0!sh=3X!#C`&fO2S8PO7!#jk/9!uW@3XQ8Pf:!~f+!sQ,!#jw/!sg-!$,s+3XO2S8QO!$>ON=!$>O%8RO1Q!$>L'8RO1S8SO2!#kBG!#:I9!$su34a!$sf-f5Q6r!$&I/!#j[&5!s646uO4!#iw~!#iwF6iO2S8T!#irZT!#xp,!sv$36O2S8U!$t>~!$t>,8T!u%H!t{+8UO!$t>;!$s{Z!s+$!$ss?1af1!#:t+!#;41!$[G'26f3!#ww-4O!$:?,!#;/+f5O2S8V!#;1%!$s_a3X!}&/!#;;8;!$sY~Q5A!tP-8Q!$9<-!#:}+Y!#36,^!$q_~!$q_WeO3S8W!{{$!#;%583!$pl]!'Wq$0f1O2S8X!#:b2!yC-2O2S8Y!#TwEW!xb0f^!#Tq10O?i2f2Zi!s6$fQ8O!#8s&7ReQ5?Q7SQ7V!#|53!+7N+!#:y3!+?$2!#:Z$O2O1S8Z!va$7!#S,$M^f0O1g02N>!sP&8!$wk$RO!$h~$d!#Kc-!$`R+!#97/Q!#975!tQ58!tQ,!$Py@!#}@O!s%%!$O~8hO2!$PX+7a!#UX+!#o%:6CQ4U!#}D`8Q7lO4f8Q6L!$>P-!s+$7b!#|r-!$={9!su3!sa&m!%/v0!t$,o!sn1!#}p~!#}pH!$>B$8\!#:|Z\!#:|21HO2S8]!#:|~!#:|-\!#:|N\!$A90TO2S8^!s4'eO2S8_O3S8`!#;H<!#[OW!#f:$!t4%PO2S8a!u''!s}`!uJ%]Q8aO3Q7gQ8`!s}37o!#sk{!~=>!#=M$5f7!#3|$7Q26f5!$Q3'!sE&7f8!sE%8!#sM%YO!#Qz17!#Qz$8!#7t'!sP$5f6O2S8bO2f7!#88&1R!%2z$!#oS$b!sc$f8O2O3f=!#>;7!#>GN!#t85!#>Y'Q!#>V32nQ!+to'!$%>%!#6\6A!#6\&!#?/2p+01Hp+01LO>!#?9~A!#8V88Z!$Q\0!#?F+T!#9E,^!$#za!s%%!#8T8jO2Q6I!$OCUlf:!#7T,:!#7x$2!#7G1:Q7b!#7f=:!s<'AQ1uf:O2!#7m1!%P%0!sL%9O2!tH27mO!%P'^!$KOL!~_%_!#Ju&LO2O3S8cO!%4u;!tWRy!#6SI7q!tAl!$JeBm!t6i81Q7z!sd\!$Iy9@O6Q7}!#8{g8^!#8pl4eQ8^!#8p%c!s}J!vU;!$Lm;AO6!#IG1!$-axi2g4__x!s^%gi2h5__x1!#5@$h!#:9%B!$-~i!s%&!$Km+0Q8V!#^e,!$Kj+:!#^~0!$K`+:Q7k!s?0@!sX,!%az-`fBQ1af:!#L,,1R!#;A$!$~3$6f7f9O2!sa$f;!':9$!$L$/9O2fF!#;q,!#Lg,9!#<F$!$0qR!#;eZg!s+$h!#;q$!s+$!$1'HDQ3KQ3R!$1'>!#<L19!#Lk$!#t%+!#<V39!#<V'!#:\,fbfj!$1A&@p+01Dp+033OH!#:s-p+01kO?Q7S!#O:$TQ7UQ5?Q2`fQO!,L_+!s3&!,>~K37O1O8S8!#bl$fQO3S8e!sg$JfQ!,9q&S8fQ2QO2S8gO2S8hO2Q5?g02O^S8ifQO1g02Q=S8j!s2&RXg02T3!#P{+g02UDQ8i!#O/%Q8j!s0&p+01dO3f9f8O7g02U_!s[0W7!s[C6O4Q5?!ur-8hg02WR!s8%!ss,p,3HRLp+01`!#QI$!%D7-!zx$g02XjS8k!#y`'g02Z>S8l!#Px$!%]<%!%DY&[R!&_b]f3g02\e!we@!'-I'74Q76f0Q7:Q7;Q7<Q!%8}$!%8H%!%9&'2!$Q6%S8m!$'~6!%8S:!%8I%!%9q+C!sm'nQ!%5a$9O!#4p$!%5c-!~I%8k!#^`,!vE3!%5{Y8Q5?Q8eQ8gQ6|Q!zU&!x2'+01\Q!%IM$!s@%8fQ!x<55E!{aJ:O1O8!%Iv-^7!s]G;!'5[$!wc025Q!%?\$!%?=$!%?+&!#X,/8!%9c,!x9,!wuN8n!t0$A!s+$B!s+$C!s+$D!s+$E!s+$F!tN$!%:~%!+kU0!#4<3;!#4<&!tg,!s$,eO:!xf4!vyL<!vy$!%;te8fQ2Q!%;-,b!%;$-26!#4P%!u#$f>f!~y$Z!%;378f!%;3&!sM&Y!sM7O!%;3&7Te!$=W%!$?S$1!%:M&7[!,?O18<!&cR7!$>M/!s='!#rn-!#^h$!,&K38[!#9F+!/>L$8oO!+|v2!s9$1aQ2mQ!#^L+!s$%!u>$bp+01VQ7OQ8HO6Q7UeO!%=b1!&feVp!%3^@?eQ5oeQ5?!uC&1v!sW+!&fj8!sE+!vF,S8p!sE'm!sE+!&fq+S8q!&fm$!t5$8pQ8qp+02ap+02`!uO$5p!ua$Q5?Q5mQ5n!vt$3Q1uQ!&kM,g02_J!&[]&fX!#S4+4n!&k`$f3fD!$8K21!%U9@6L!#`+/1Q4o!#N0D!#\VV8!$lq2r!#HCGr!$s-37O2S8s!$lQ'!%uN4!tm;!t@V[!u0$s!+DZ,!$CST!%tZ<!#ZA$8Xf!#F%%75!~8%!#ZZ+!#k4%tf3!#Ei'!#qo$WQ1Xf4!#Eq&!#3O%!$DC8!%t83!#7]3Q27f7O1f8!&r:$!$?/6!$'UUI!#M3+!%%PC!w6$M!%%91f0f8f3O2!t`9!#q7W!z`G!$Uu+u!#NG+u!xYI!xJ'aQ8XQ2=!w{%8t!#p99f0!w@,2!#[R0O=i2i3Haw!s~$!$<~$Ii2j2H!%H3$ji2k2H!%Fh$k!s+$!#9}$!'^A$2fEO4O4i2l3A4!tu%li2m3A4!u0%mi2n3A4!%ym$ni2o3A0!#qS$oi2p3A3!s3%pi2q3A2!s3%qi2r3A!uw&ri2s3A1!s@%si2t3HF!#_6$ti2u3Hag!s3$!$#[%i2v3Hms!s9$v!s+$Gi2w3Hg!%IM$wi2x3Hso!s3$x!%IZDy5Hfil!%J^$y!sUEz3Hf!t7%z!sSE{3A!#Rd%{!sSC!s+$v!%K+>!sL+4!sr7126!sL15!sL=i2|1e!vX$|i2}3MHm!s3$}i2~1T!s1$~i303HINpB0130i314HOUT!s4$1!s~+0!um:325Hstrm!sU$2!vDD333HPB!sS$3!sSE43HHD!sS$4!sSE53HPV!sS$5!sSE62HW!sR$6!sRE72HS!sR$7!sRE83Hsp!sS$8!sS?!{-$393Ho!zJ$39i3:3Ha!{-$3:!w;E;4Eout!sT$;!sTE<3E!&@:$3<!u8E=2Lh!sR$=!sRE>2L!uc%>!sRE?2Lw!sR$?!v7E@2HC!sR$@i3A3H!%X1$3Ai3B2MF!s2$B!t?EC3HA!|+$3C!sSED3HR!z$%D!sSEE3HR!tn%E!sSC!wcEF2Z!xe%F!sRC!s+$f!sxEG2Zs!sx$G!sxHe!ugEH2C!xV%H!sREI2C!xV%I!xVEJ4HGR!s`$3Ji3K2!%]U$3K!t4EL2!%]T$3L!sREM4H!%]T%3M!sTEN5H!%\~&3N!sUEO5Hlen!w6%O!sUEP3H!%]$$3P!sSEQ3H!%]$$3Q!sS'!%]$:i3R4Elb!tV%Ri3S3Eh!s3%S!yGET3Ew!sS%T!sSEU2H!}E%U!sREV2H!#8:$!%bo'10!u6;W3WhspB213Wi3X2P1!s_$Xi3Y3P12!s3$Yi3Z3P1!s@%Zi3[3P!#<`$3[i3\3HDI!s3$\i3]1X!s1$]i3^1!#::$^i3_2m!sb%_i3`4reg!uk%`o").
Qed.

End Walk.
End FXG.
