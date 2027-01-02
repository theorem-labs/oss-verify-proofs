(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.MallocP Require Import RMallocRep RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzGhost GzEnv GzMem GzBridgesF GzModels GzObl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzI Require IInitP IInstRSi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzP Require GzErrno14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzR Require PAvail PLook PDecomp PFetch PRead PApi PGetc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzRU Require PUngetc PGets.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_GzOblRead () := KReplay.lz_vm "##[8C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit3GzI6IInitP>iinit2_specS_PI!s}_6GzInst4GzSt3GSt00C!suf8GzModels3GDS!tng5GzEnv3gcl!toi!uf$4gptr!w[cD9DrvGzDefs5ggops!v^rIS!swp;gm_strerror!t#p:gm_d_!zW$!s~p<!s~$deflate!u$vreset!w%td_param!x{q8!t#$end!u}ti!x#zi_in!x#yi!x#v8!s~$endK47Corelib4Init5Logic2eq01!t>`4Spec5Monad1MI!t219Datatypes3sum00I!#4EaI6IRealS6istate00!t>,7Numbers7BinNums1Z!#6Ra!t=-;g!ya&_of!sz`2Gz5GzOps7gmalloc!sti6gfresh!yMp5gm_c!~Hh4GzSt5gadd!#7Bg!#;{$4genv!sum6gframe!v`txsK!zBbH<GzStackTable:gz_xcallee02!uujMem=g_!zN%_specI!#3/63and!|~/!#3J10!~X<4bool00C56Stdlib6ZArith6BinInt1Z3lebK!scA1!sc<2le!sB<6leb_l!xBa7M!v5$P=R!s/%_iface=RMALLOC_STACKK!}zb;GzContracts9gz_!xM&;!xMm<g_fresh!xL$!|Cm9g_mem_i!}?o5g_stk!svm;g_stack_sep!#35n_perm!tupown_wri!#?<h!tu,u!#8fh!wd+po!vfn=g_frame_trans!s~m<!s~'mono!t}vabove!t}pheap_below!s}m:!s}&img!s{m8g_lo!syq:g_sp_bou!#Izh!s{%7g_relroK!#:k;1K!#Dk>2!sD=8positive!sKI3!#;A<add!z\powned_align!s~g9GzOblRead;gm!yb%top".
Open Scope Z_scope.

Section Img.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The read proofs' [law_img]: the stack's low bound above the image, the stack pointer below 2^63. *)
Lemma gm_law_img : forall c s m O sp tp lo, genv c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Proof.
  intros c s m O sp tp lo E. split; [exact (g_lo_img c s m O sp tp lo E)|].
  pose proof (g_sp_bound c s m O sp tp lo E). lia.
Qed.

(** zlib 1.4: errno's cell (tp - 164) at [genv]: it exists, lies apart from the free stack and from every owned
    block (tp is the image's RATP, below GLOBALS_TOP <= lo; owned blocks lie below 0x10000 or above 0x60000). *)
Lemma g_errno_cell : GzErrno14.errno_cell_law gaddr genv.
Proof.
  intros c s m O sp tp lo E.
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & (errv & ERRC) & TP & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split; [exists errv; exact ERRC|].
  split; [rewrite TPr; unfold RATP; lia|].
  split; [rewrite TPr; unfold RATP, GLOBALS_TOP in *; lia|].
  apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
  rewrite TPr. unfold RATP in *. lia.
Qed.

(** zlib 1.4: writes in the free stack, the owned blocks and errno's cell keep [genv] and frame the caller with
    nothing ([genv_munch_e], and [genv_sys]'s frame argument with the owned blocks added). *)
Lemma g_errno_write : GzErrno14.errno_write_law gaddr genv gframe.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI' ERR'.
  pose proof E as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  assert (TPr : bv_unsigned tp = RATP) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split.
  - eapply genv_munch_e with (s' := s);
      [exact E| exact MU| exact WM| exact MI'| | | | lia| lia| exact ERR'| reflexivity| apply ghost_keep_eq; reflexivity].
    + constructor; [left; cbn [fst]; exact LOC|]. constructor.
      * right; left. cbn [fst snd]. rewrite TPr.
        unfold RATP, RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      * apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). right; right.
        exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
    + intros a Ha. cbn [outside]. split; [| split].
      * unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * rewrite TPr. unfold RATP, RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
      * apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
        destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
        unfold RAUXV_CELL, RELRO_LO, RELRO_HI, GLOBALS_TOP in *. lia.
    + destruct (stk_split psegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
      exact (stk_wmono_g _ _ _ _ ST1 WM).
  - split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_eq; reflexivity]]].
    intros a Ha Hk' _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia.
    pose proof (gkept_own c s m O sp tp lo a E Ha Hk') as (O1 & O2).
    cbn [outside]. split; [exact O1|]. split; [| exact O2].
    rewrite TPr. intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
    + unfold RATP, GLOBALS_TOP in *. lia.
    + destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
      unfold RATP, GLOBALS_TOP in *. lia.
    + unfold gstatic, RERRNO, RATP in *. lia.
Qed.

(** law_heap_top at [genv] (IRealS's inflateInit2 takes it). *)
Lemma gm_heap_top : forall c s m O (sp tp : word) lo,
  genv c s m O sp tp lo -> Forall (fun iv => snd iv <= 2 ^ 47) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo (HP & _). apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & H4 & _).
  pose proof alloc_ceiling_lt_2p47. lia.
Qed.

End Img.

(** [gm_hyp], plus the single env laws the read proofs and IBridge take one by one, and their callees. *)
Ltac gm_rhyp :=
  first [ gm_hyp
        | exact gm_law_img | exact g_heap_below | exact g_client_laws | exact g_client_sp | exact g_rd_frame
        | exact g_stk | exact g_stack_sep | exact g_perm | exact g_own_write | exact g_push | exact g_pop
        | exact g_frame_trans | exact g_frame_mono | exact g_frame_above | exact g_heap_img | exact g_lo_img
        | exact g_sp_bound | exact g_relro
        | solve [eapply g_free_null_spec; gm_num] | solve [eapply g_fresh_spec] | solve [eapply br_read_eof; gm_num]
        | solve [split; gm_num] ].

Section Read.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

(** gz_error at the instance. *)
Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of gaddr genv gframe.

(** zlib 1.4's read chain: the errno laws, gz_decomp (no inflate contract on the read-at-EOF path), and gz_look's
    IRealS inflateInit2 (S form) / inflateReset at [genv]. *)
Local Ltac gm_r14 :=
  first [ gm_rhyp | exact g_errno_cell | exact g_errno_write | exact g_owned_align | exact gm_heap_top
        | exact ERR ].

Lemma gm_avail : gz_avail_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PAvail.gz_avail_ok with (read_stack := gm_xs XRead). all: gm_r14. Qed.

Lemma gm_availD : gz_avail_stmtD psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                    gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PAvail.gz_avail_okD with (read_stack := gm_xs XRead). all: gm_r14. Qed.

Lemma gm_decomp : PDecomp.gz_decomp_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout
                    gm_i_tin gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PDecomp.gz_decomp_ok. all: first [gm_r14 | exact gm_availD]. Qed.

(** IRealS's inflateInit2 at [genv] (S form). *)
Lemma gm_iinit2 : GzReadCallsG.iinit2_specS psegs gops (gm_xs XInflateInit2_) gaddr gm_zri gm_i_tin gm_i_tout
                    gm_iblocks genv gframe.
Proof. ltac2:(KReplay.run1z_chk (kr_t_GzOblRead ()) [] "##7Zp%1p'2g0000g001GS10g002VS11g003gg0057S12g006Ep,4CE__Q!sB$7Vg008gS13p,9vsnprintfg00:@S14!sQ&O1g00;XS15g00=2S16g00>JS17g00?cS18!sO/A9S19!s7/BQS1:!s7/CkS1;g00ECS1<!s?+O>S1=g00FYS1>g00G3S1?Q!u@$H=g00H\S1@Q12!si$ImS1AO2O2g00JKQ10Q!uT$K_Q!sZ$O1Q12Q11Q!sX&Q1=O5g00Lm!sF>O4!su$N:S1Bg00OMg00P\!tn&p,4RN__!sH$Qkg00S<S1Cg00TOS1D!tb$Uj!sR1!t-0!v~0Q!vy-Q15Q16Q17Q!ve-Q!v`-Q!v[-Q1;Q!vQ-Q1BQ1AQ1Ag00WBg00W]S1Eg00X7S1Fg00XWS1Gf1f0!u-$Y4S1HO3g00YTS1If2f1O2pB1000S1JQ1I!sP%Q1EQ1FQ1G!sG%Q1HO3S1K!sO%Q1KQ1If3f2!sa'g00Z0!s`%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1S1L!u2%Q1JpB1120!s+$1S1Mf!sz$PS1NQ!wP$\1S1OO1Q1>!tf$HO2S1P!tt+Q!sM$Q1OO!t{'dO3i221HpB2122OAg00]I!{],!w[~!{-%g00^`!yN6`4!s;6aD!s;6bZ!s;6ck!s;6eA!s;6fR!s;6gbg00i:g00jQg00ki!sJ6m@!s;6nU!s;6oh!s;511=!s;62OQ1Ig012jS1Qg013HS1RQ!s%4g013mO1!s$'S1S!s/'TQ1CQ1D!xM%Ig014RQ1QQ1S!{g&!xg$S1U!sM/LQ1Mf0Q!sb,Q!yH0!sy0!yH%!yC%!s`,U!s`9U!s`;O4g014o!uw66G!s;3OOo").
Qed.

(** IRealS's inflateReset at [genv]. *)
Lemma gm_ireset : GzReadCallsG.ireset_spec psegs gops (gm_xs XInflateReset) gaddr gm_zri gm_i_tin gm_i_tout
                    gm_iblocks genv gframe.
Proof. eapply IInstRSi.ireset_spec_P. all: gm_r14. Qed.

Lemma gm_look : gz_look_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                  gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof.
  eapply PLook.gz_look_ok with (cstack_of := gm_cs) (init2_stack := gm_xs XInflateInit2_)
                               (reset_stack := gm_xs XInflateReset).
  all: first [ gm_r14 | exact gm_avail | exact gm_iinit2 | exact gm_ireset ].
Qed.

Lemma gm_fetch : gz_fetch_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PFetch.gz_fetch_ok. all: first [gm_r14 | exact gm_look | exact gm_decomp]. Qed.

Lemma gm_read : gz_read_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                  gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PRead.gz_read_ok. all: first [gm_r14 | exact gm_fetch | exact gm_decomp]. Qed.

Lemma gm_read0 : gz_read0_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                   gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PRead.gz_read0_ok. all: first [gm_r14 | exact gm_fetch | exact gm_decomp]. Qed.

Lemma gm_ob_gzread : gzread_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PApi.gzread_ok. all: first [gm_r14 | exact gm_read]. Qed.

Lemma gm_ob_gzfread : gzfread_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PApi.gzfread_ok. all: first [gm_r14 | exact gm_read]. Qed.

Lemma gm_ob_gzgetc : gzgetc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PGetc.gzgetc_ok. all: first [gm_r14 | exact gm_read0]. Qed.

Lemma gm_ob_gzgetc_ : gzgetc__stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PGetc.gzgetc__ok. all: first [gm_r14 | exact gm_read0]. Qed.

Lemma gm_ob_gzdirect : gzdirect_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PFetch.gzdirect_ok. all: first [gm_r14 | exact gm_look]. Qed.

Lemma gm_ob_gzungetc : gzungetc_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe rd_eof.
Proof. eapply PUngetc.gzungetc_ok. all: first [gm_r14 | exact gm_look | exact gm_fetch]. Qed.

Lemma gm_ob_gzgets : gzgets_stmt psegs gops gfuel gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe gclient rd_eof.
Proof. eapply PGets.gzgets_ok. all: first [gm_r14 | exact gm_fetch]. Qed.

End Read.
